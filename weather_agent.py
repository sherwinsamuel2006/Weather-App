#!/usr/bin/env python3
"""
Weather Agent: Open-Meteo -> Gmail. Standard library only (Python 3.8+).

SETUP (once)
  1. Turn on 2-Step Verification in your Google Account.
  2. Create an App Password: https://myaccount.google.com/apppasswords
  3. Set the environment variables (or just type them when asked):
       GMAIL_ADDRESS=sender@gmail.com
       GMAIL_APP_PASSWORD=your16charpassword
       RECEIVER_EMAIL=receiver@example.com

USAGE
  python weather_agent.py                               # interactive (send once or schedule)
  python weather_agent.py --lat 11.0168 --lon 76.9558 --sender sender@gmail.com --to receiver@example.com
  python weather_agent.py --lat 11.0168 --lon 76.9558 --at 07:30            # daily at 07:30 local time
  python weather_agent.py --lat 11.0168 --lon 76.9558 --at 07:30,18:00 --run-now
  python weather_agent.py --lat 11.0168 --lon 76.9558 --every 3h            # every 3 hours (or 180)
  python weather_agent.py --inbox                       # answer email requests

INBOX MODE: from your own Gmail, send yourself a mail with the subject
  weather-request 11.0168,76.9558
and the agent replies with the report. Processed mails get the label "weather-done".
"""

import argparse
import csv
import email
import getpass
import html
import imaplib
import io
import json
import os
import re
import smtplib
import ssl
import sys
import time
import urllib.parse
import urllib.request
from datetime import datetime, time as dt_time, timedelta
from email.header import decode_header, make_header
from email.message import EmailMessage
from email.utils import parseaddr

API_URL = "https://api.open-meteo.com/v1/forecast"
TAG = "weather-request"
DONE_LABEL = "weather-done"

WEATHER_CODES = {
    0: "Clear sky", 1: "Mainly clear", 2: "Partly cloudy", 3: "Overcast",
    45: "Fog", 48: "Rime fog", 51: "Light drizzle", 53: "Drizzle",
    55: "Heavy drizzle", 56: "Freezing drizzle", 57: "Heavy freezing drizzle",
    61: "Light rain", 63: "Rain", 65: "Heavy rain", 66: "Freezing rain",
    67: "Heavy freezing rain", 71: "Light snow", 73: "Snow", 75: "Heavy snow",
    77: "Snow grains", 80: "Light showers", 81: "Showers", 82: "Violent showers",
    85: "Snow showers", 86: "Heavy snow showers", 95: "Thunderstorm",
    96: "Thunderstorm with hail", 99: "Severe thunderstorm with hail",
}


EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")


def validate_email(address):
    """Validate a single email address and return its stripped form."""
    cleaned = address.strip()
    if not EMAIL_RE.fullmatch(cleaned):
        raise ValueError(f"Invalid email address: '{cleaned}'")
    return cleaned


def parse_recipients(raw):
    """Parse and validate a comma-separated list of receiver email addresses."""
    seen = []
    for part in raw.split(","):
        item = part.strip()
        if not item:
            continue
        addr = validate_email(item)
        if addr.lower() not in {x.lower() for x in seen}:
            seen.append(addr)
    if not seen:
        raise ValueError("At least one receiver email address is required.")
    return seen


def check_coords(lat, lon):
    lat, lon = float(lat), float(lon)
    if not (-90 <= lat <= 90 and -180 <= lon <= 180):
        raise ValueError("Latitude must be -90 to 90 and longitude -180 to 180.")
    return lat, lon


TIME_RE = re.compile(r"^(\d{1,2}):(\d{2})(?:\s*([ap]m))?$", re.IGNORECASE)
INTERVAL_RE = re.compile(
    r"^(\d+(?:\.\d+)?)\s*(m|min|mins|minute|minutes|h|hr|hrs|hour|hours)?$",
    re.IGNORECASE,
)


def parse_schedule_times(raw):
    """Parse comma-separated clock times (24h HH:MM or 12h HH:MM AM/PM) into sorted time objects."""
    times = set()
    for part in raw.split(","):
        token = part.strip()
        if not token:
            continue
        match = TIME_RE.fullmatch(token)
        if not match:
            raise ValueError(f"Invalid time '{token}'. Use HH:MM (e.g. 07:30 or 7:30 PM).")
        hour, minute, meridiem = int(match.group(1)), int(match.group(2)), match.group(3)
        if not (0 <= minute <= 59):
            raise ValueError(f"Invalid minute in '{token}'.")
        if meridiem:
            if not (1 <= hour <= 12):
                raise ValueError(f"Invalid 12-hour value in '{token}'.")
            meridiem = meridiem.lower()
            if meridiem == "am":
                hour = 0 if hour == 12 else hour
            elif hour != 12:
                hour += 12
        elif not (0 <= hour <= 23):
            raise ValueError(f"Invalid 24-hour value in '{token}'.")
        times.add(dt_time(hour, minute))
    if not times:
        raise ValueError("Provide at least one schedule time (e.g. 07:30).")
    return sorted(times)


def parse_interval_minutes(raw):
    """Parse an interval such as '180', '30m', or '3h' into minutes (>= 1)."""
    match = INTERVAL_RE.fullmatch(raw.strip())
    if not match:
        raise ValueError(f"Invalid interval '{raw}'. Examples: 30m, 3h, or 180.")
    value = float(match.group(1))
    unit = (match.group(2) or "m").lower()
    minutes = value * 60 if unit.startswith("h") else value
    if minutes < 1:
        raise ValueError("Schedule interval must be at least 1 minute.")
    return minutes


def format_interval(minutes):
    """Format an interval in minutes cleanly for console output."""
    if minutes >= 60 and minutes % 60 == 0:
        hours = int(minutes // 60)
        return "1 hour" if hours == 1 else f"{hours} hours"
    if minutes == 1:
        return "1 minute"
    return f"{minutes:g} minutes"


def next_scheduled_run(times, after=None):
    """Return the next local datetime matching one of the sorted schedule times."""
    ref = after or datetime.now()
    for t in times:
        candidate = datetime.combine(ref.date(), t)
        if candidate > ref:
            return candidate
    return datetime.combine(ref.date() + timedelta(days=1), times[0])


def sleep_until(target):
    """Sleep in short slices until target local datetime so wakeups and Ctrl+C work reliably."""
    while True:
        remaining = (target - datetime.now()).total_seconds()
        if remaining <= 0:
            return
        time.sleep(min(30, remaining))


# ---------- Tool 1: get weather ----------
def fetch_weather(lat, lon):
    params = {
        "latitude": lat,
        "longitude": lon,
        "current": "temperature_2m,apparent_temperature,relative_humidity_2m,"
                   "precipitation,weather_code,wind_speed_10m",
        "daily": "weather_code,temperature_2m_max,temperature_2m_min,"
                 "precipitation_probability_max,uv_index_max,sunrise,sunset",
        "timezone": "auto",
        "forecast_days": 5,
    }
    url = f"{API_URL}?{urllib.parse.urlencode(params)}"
    with urllib.request.urlopen(url, timeout=20) as response:
        return json.load(response)


# ---------- Tool 2: decide what to advise ----------
CONDITION_ADVICE = [
    ({96, 99}, "Thunderstorm with hail active — stay indoors away from windows, avoid open fields, and keep vehicles sheltered if possible."),
    ({95}, "Thunderstorm nearby — move indoors, stay clear of tall trees and open water, and delay outdoor travel until it passes."),
    ({56, 57, 66, 67}, "Freezing precipitation is creating icy surfaces — avoid unnecessary travel, step carefully, and watch for black ice on roads."),
    ({75, 86}, "Heavy snow falling — wear insulated waterproof outer layers, allow extra commute time, and avoid non-essential driving."),
    ({71, 73, 77, 85}, "Snowy weather — dress in warm waterproof layers, wear slip-resistant footwear, and watch for slick pavements."),
    ({65, 82}, "Heavy rain right now — wear waterproof gear, steer clear of flooded streets, and drive slowly with headlights on."),
    ({61, 63, 80, 81}, "Rainy conditions right now — bring waterproof rain gear or a rain cover before stepping out, and watch your footing on wet surfaces."),
    ({51, 53, 55}, "Light drizzle outside — carry a light water-resistant jacket or folding cover if walking or commuting."),
    ({45, 48}, "Foggy conditions reducing visibility — use low-beam headlights, maintain extra following distance, and allow more travel time."),
    ({3}, "Overcast skies right now — mild outdoor lighting, though keep rain protection handy if clouds thicken."),
    ({2}, "Partly cloudy skies — comfortable conditions overall for outdoor errands and travel."),
]

PRECIP_OR_STORM_CODES = {
    51, 53, 55, 56, 57, 61, 63, 65, 66, 67, 71, 73, 75, 77, 80, 81, 82, 85, 86, 95, 96, 99
}


def _is_daytime(now, day):
    """Return True if current local time falls between today's sunrise and sunset."""
    try:
        now_hm = now["time"].split("T")[1][:5]
        sunrise_hm = day["sunrise"][0].split("T")[1][:5]
        sunset_hm = day["sunset"][0].split("T")[1][:5]
        return sunrise_hm <= now_hm <= sunset_hm
    except (KeyError, IndexError, TypeError, AttributeError):
        return True


def make_advice(data):
    """Generate practical, actionable advice based on current weather and today's outlook."""
    now = data.get("current", {})
    day = data.get("daily", {})

    code = now.get("weather_code")
    precip = now.get("precipitation")
    precip = 0 if precip is None else precip
    temp = now.get("temperature_2m")
    feels = now.get("apparent_temperature")
    humidity = now.get("relative_humidity_2m")
    wind = now.get("wind_speed_10m")
    wind = 0 if wind is None else wind

    day_code = (day.get("weather_code") or [0])[0] or 0
    rain_prob = (day.get("precipitation_probability_max") or [0])[0] or 0
    high = (day.get("temperature_2m_max") or [None])[0]
    low = (day.get("temperature_2m_min") or [None])[0]
    uv = (day.get("uv_index_max") or [0])[0] or 0
    daytime = _is_daytime(now, day)

    tips = []

    # 1. Existing sky / precipitation conditions
    matched_condition = False
    for codes, message in CONDITION_ADVICE:
        if code in codes:
            tips.append(message)
            matched_condition = True
            break

    if matched_condition:
        if precip > 0 and code not in PRECIP_OR_STORM_CODES:
            tips.append("Active precipitation reported — bring waterproof protection and expect damp surfaces.")
    elif code in (0, 1):
        tips.append(
            "Clear skies right now — great visibility for travel and outdoor plans."
            if daytime
            else "Clear skies tonight — good visibility for evening travel."
        )
        if precip > 0:
            tips.append("Active precipitation reported — bring waterproof protection and expect damp surfaces.")
    elif precip > 0:
        tips.append("Active precipitation detected — bring waterproof protection and expect damp surfaces.")

    # 2. Forecast changes later today not yet shown by current condition
    if day_code >= 95 and code not in (95, 96, 99):
        tips.append("Thunderstorms are forecast later today — plan indoor backups and monitor updates before heading out.")
    elif rain_prob >= 50 and code not in PRECIP_OR_STORM_CODES and precip <= 0:
        tips.append(f"High chance of rain later today ({rain_prob}%) — pack a waterproof jacket or rain cover just in case.")

    # 3. Temperature and feels-like comfort
    extreme_heat_now = False
    if temp is not None:
        if temp <= 0 or (feels is not None and feels <= -2):
            tips.append("Freezing temperatures — bundle up in thermal layers, gloves, and a warm hat, and limit long exposure.")
        elif temp <= 10:
            tips.append("Cold weather — wear a warm coat and layered clothing before heading outside.")
        elif temp <= 18:
            tips.append("Cool temperatures — bring a light jacket or sweater, especially in shaded or breezy spots.")
        elif temp >= 35 or (feels is not None and feels >= 38):
            tips.append("Extreme heat right now — drink plenty of water, wear light breathable clothing, and limit strenuous outdoor activity.")
            extreme_heat_now = True
        elif temp >= 29 or (feels is not None and feels >= 32):
            tips.append("Warm conditions — wear breathable clothing and keep drinking water handy outdoors.")

    if not extreme_heat_now and temp is not None and high is not None and high >= 35:
        tips.append(f"High heat expected later today (up to {high} °C) — stay hydrated and schedule demanding outdoor tasks outside peak afternoon sun.")

    if high is not None and low is not None and (high - low) >= 12:
        tips.append(f"Wide temperature swing today ({low} to {high} °C) — dress in layers you can adjust as the day changes.")

    # 4. Wind conditions
    if wind >= 40:
        tips.append("Strong winds — secure loose outdoor items, watch for falling branches, and ride or drive with extra care.")
    elif wind >= 25:
        tips.append("Breezy conditions — expect noticeable crosswinds when cycling, walking, or driving on open roads.")

    # 5. Humidity
    if humidity is not None:
        if humidity >= 85 and temp is not None and temp >= 24:
            tips.append("High humidity makes the air feel muggy — pace outdoor exertion and hydrate often.")
        elif humidity <= 25:
            tips.append("Very dry air — drink water regularly and use moisturizer or lip balm if outdoors for long.")

    # 6. Daytime UV protection
    if daytime:
        if uv >= 8:
            tips.append("Very high UV index today — apply broad-spectrum sunscreen, wear sunglasses and a hat, and seek shade around midday.")
        elif uv >= 6:
            tips.append("High UV levels today — use sunscreen and sunglasses if spending extended time outdoors.")

    return tips or ["Conditions look calm — enjoy your day and stay weather-aware."]


def forecast_rows(data):
    d = data["daily"]
    rows = []
    for i, date in enumerate(d["time"]):
        rain = d["precipitation_probability_max"][i]
        rows.append([
            date,
            WEATHER_CODES.get(d["weather_code"][i], "Unknown"),
            d["temperature_2m_min"][i],
            d["temperature_2m_max"][i],
            "N/A" if rain is None else rain,
        ])
    return rows


HEADERS = ["Date", "Condition", "Min °C", "Max °C", "Rain %"]


# ---------- Tool 3: compose the email ----------
def build_email(data, lat, lon, sender, recipients):
    now = data["current"]
    day = data["daily"]
    condition = WEATHER_CODES.get(now["weather_code"], "Unknown")
    rows = forecast_rows(data)
    tips = make_advice(data)

    rain_prob = (day.get("precipitation_probability_max") or [None])[0]
    uv_max = (day.get("uv_index_max") or [None])[0]

    details = [
        ("Condition", condition),
        ("Temperature", f"{now['temperature_2m']} °C"),
        ("Feels like", f"{now['apparent_temperature']} °C"),
        ("Humidity", f"{now['relative_humidity_2m']} %"),
        ("Wind", f"{now['wind_speed_10m']} km/h"),
        ("Precipitation", f"{now['precipitation']} mm"),
        ("Rain chance (today)", "N/A" if rain_prob is None else f"{rain_prob} %"),
        ("Max UV index", "N/A" if uv_max is None else f"{uv_max}"),
        ("Sunrise", day["sunrise"][0].split("T")[1]),
        ("Sunset", day["sunset"][0].split("T")[1]),
    ]
    local_time = now["time"].replace("T", " ")

    msg = EmailMessage()
    msg["From"] = f"Weather Agent <{sender}>"
    msg["To"] = ", ".join(recipients)
    msg["Subject"] = f"Weather report: {condition}, {now['temperature_2m']} °C ({lat}, {lon})"

    text = [f"Weather at {lat}, {lon} (local time {local_time})", ""]
    text += [f"{k}: {v}" for k, v in details]
    text += ["", "What to do (Weather Advice):"] + [f"- {t}" for t in tips]
    text += ["", " | ".join(HEADERS)]
    text += [" | ".join(map(str, r)) for r in rows]
    msg.set_content("\n".join(text))

    def table(table_rows):
        cell = 'style="border:1px solid #ccc;padding:6px 10px"'
        return '<table style="border-collapse:collapse">' + "".join(
            "<tr>" + "".join(f"<td {cell}>{html.escape(str(c))}</td>" for c in r) + "</tr>"
            for r in table_rows
        ) + "</table>"

    map_link = f"https://www.google.com/maps?q={lat},{lon}"
    msg.add_alternative(f"""\
<html><body style="font-family:Arial,sans-serif">
<h2>Weather report</h2>
<p><a href="{map_link}">{lat}, {lon}</a> · local time {local_time}</p>
{table(details)}
<h3>What to do (Weather Advice)</h3>
<div style="background:#f5f8fa;border-left:4px solid #2b6cb0;padding:8px 14px;margin:8px 0">
<ul style="margin:4px 0;padding-left:18px">{"".join(f"<li>{html.escape(t)}</li>" for t in tips)}</ul>
</div>
<h3>5-day forecast</h3>
{table([HEADERS] + rows)}
<p style="color:#777;font-size:12px">Data: Open-Meteo.com</p>
</body></html>""", subtype="html")

    buffer = io.StringIO()
    writer = csv.writer(buffer)
    writer.writerow(HEADERS)
    writer.writerows(rows)
    msg.add_attachment(buffer.getvalue().encode("utf-8-sig"),
                       maintype="text", subtype="csv", filename="forecast.csv")
    return msg


# ---------- Tool 4: send through Gmail ----------
def send_email(msg, sender, password, recipients=None):
    context = ssl.create_default_context()
    with smtplib.SMTP_SSL("smtp.gmail.com", 465, context=context, timeout=30) as smtp:
        smtp.login(sender, password)
        smtp.send_message(msg, from_addr=sender, to_addrs=recipients)


def run_agent(lat, lon, sender, password, recipients):
    print(f"Fetching weather for {lat}, {lon} ...")
    data = fetch_weather(lat, lon)
    now = data["current"]
    condition = WEATHER_CODES.get(now["weather_code"], "Unknown")
    tips = make_advice(data)
    print(f"Current weather: {condition}, {now['temperature_2m']} °C")
    print("Advice:")
    for tip in tips:
        print(f"  - {tip}")
    msg = build_email(data, lat, lon, sender, recipients)
    send_email(msg, sender, password, recipients)
    print(f"Report sent from {sender} to {', '.join(recipients)}")


def run_once_safe(lat, lon, sender, password, recipients, continue_on_error=True):
    """Run one report cycle; optionally absorb transient OSError while still failing fast on auth errors."""
    try:
        run_agent(lat, lon, sender, password, recipients)
    except smtplib.SMTPAuthenticationError:
        raise
    except OSError as error:
        if not continue_on_error:
            raise
        print(f"Failed, will try again at next scheduled run: {error}")


def run_scheduler(lat, lon, sender, password, recipients, times=None, interval_minutes=None, run_now=False):
    """Run weather reports on a daily time schedule or repeating interval until interrupted."""
    if bool(times) == bool(interval_minutes):
        raise ValueError("Provide either daily times or interval_minutes.")

    if times:
        label = ", ".join(t.strftime("%H:%M") for t in times)
        print(f"\nScheduler started for ({lat}, {lon}) — daily at {label} (local time).")
    else:
        print(f"\nScheduler started for ({lat}, {lon}) — every {format_interval(interval_minutes)}.")

    if run_now:
        run_once_safe(lat, lon, sender, password, recipients, continue_on_error=True)

    last_target = None
    while True:
        if times:
            anchor = max(datetime.now(), last_target + timedelta(seconds=1)) if last_target else datetime.now()
            target = next_scheduled_run(times, after=anchor)
            last_target = target
        else:
            target = datetime.now() + timedelta(minutes=interval_minutes)

        print(f"Next report scheduled for {target.strftime('%Y-%m-%d %H:%M:%S')} (local time). Press Ctrl+C to stop.")
        sleep_until(target)
        run_once_safe(lat, lon, sender, password, recipients, continue_on_error=True)


# ---------- Inbox mode: read requests from Gmail ----------
def check_inbox(sender, password, recipients=None):
    context = ssl.create_default_context()
    with imaplib.IMAP4_SSL("imap.gmail.com", 993, ssl_context=context) as imap:
        imap.login(sender, password)
        imap.select("INBOX")
        # Gmail search syntax. Only your own mails are accepted.
        query = f'"from:{sender} subject:{TAG} newer_than:1d -label:{DONE_LABEL}"'
        status, found = imap.search(None, "X-GM-RAW", query)
        if status != "OK":
            raise RuntimeError("Gmail search failed.")

        target_recipients = recipients or [sender]
        for number in found[0].split():
            _, parts = imap.fetch(number, "(BODY.PEEK[HEADER])")
            header = email.message_from_bytes(parts[0][1])
            if parseaddr(header.get("From", ""))[1].lower() != sender.lower():
                continue
            subject = str(make_header(decode_header(header.get("Subject", ""))))
            match = re.search(rf"{TAG}\s+(-?\d+(?:\.\d+)?)\s*,\s*(-?\d+(?:\.\d+)?)",
                              subject, re.IGNORECASE)
            try:
                if not match:
                    raise ValueError(f"Use the subject: {TAG} 11.0168,76.9558")
                lat, lon = check_coords(*match.groups())
                run_agent(lat, lon, sender, password, target_recipients)
            except ValueError as error:
                print(f"Skipped '{subject}': {error}")
            except Exception as error:  # network problem: retry on next check
                print(f"Failed '{subject}', will retry: {error}")
                continue
            imap.store(number, "+X-GM-LABELS", f'("{DONE_LABEL}")')


def _prompt_until_valid(prompt_text, parser_fn):
    """Repeatedly prompt until parser_fn(input) succeeds without raising ValueError."""
    while True:
        try:
            return parser_fn(input(prompt_text))
        except ValueError as error:
            print(error)


def resolve_sender(cli_sender):
    """Get and validate the sender Gmail address from CLI, env, or interactive input."""
    raw = cli_sender or os.getenv("GMAIL_ADDRESS")
    return validate_email(raw) if raw else _prompt_until_valid("Sender Gmail address: ", validate_email)


def resolve_password():
    """Get the sender Gmail App Password from env or interactive input."""
    raw = os.getenv("GMAIL_APP_PASSWORD")
    if raw:
        cleaned = "".join(raw.split())
        if cleaned:
            return cleaned
        raise ValueError("GMAIL_APP_PASSWORD is empty.")
    while True:
        entered = "".join(getpass.getpass("Sender Gmail App Password: ").split())
        if entered:
            return entered
        print("App Password cannot be empty.")


def resolve_recipients(cli_to=None, use_env=True):
    """Get and validate receiver email address(es) from CLI, env, or interactive input."""
    raw = cli_to or (os.getenv("RECEIVER_EMAIL") if use_env else None)
    if raw:
        return parse_recipients(raw)
    return _prompt_until_valid("Receiver email address(es) (comma-separated): ", parse_recipients)


def prompt_coords(prompt_text):
    """Prompt until valid latitude,longitude is entered, or return None if user enters q."""
    while True:
        entry = input(prompt_text).strip()
        if entry.lower() == "q":
            return None
        try:
            return check_coords(*entry.split(","))
        except (ValueError, TypeError):
            print("Invalid input. Example: 11.0168,76.9558")


def prompt_schedule_interactive():
    """Guide the user through setting up a daily or interval weather report schedule."""
    coords = prompt_coords("\nEnter latitude,longitude to schedule (or q to cancel): ")
    if coords is None:
        return None
    lat, lon = coords

    print("\nSchedule options:")
    print("  1. Morning briefing — daily at 07:30 (recommended)")
    print("  2. Morning & evening — daily at 07:30 and 18:00")
    print("  3. Custom daily time(s) (e.g. 08:00 or 08:00, 20:00 or 7:30 PM)")
    print("  4. Repeat at fixed interval (e.g. 30m, 1h, 3h)")
    print("  5. Cancel")

    times = None
    interval_minutes = None
    default_now = False

    while True:
        choice = input("Choose an option [1-5] (default 1): ").strip() or "1"
        if choice == "1":
            times = [dt_time(7, 30)]
            break
        if choice == "2":
            times = [dt_time(7, 30), dt_time(18, 0)]
            break
        if choice == "3":
            times = _prompt_until_valid(
                "Enter daily time(s), comma-separated (e.g. 07:30, 19:00): ",
                parse_schedule_times,
            )
            break
        if choice == "4":
            interval_minutes = _prompt_until_valid(
                "Repeat every (e.g. 30m, 1h, 3h, or minutes): ",
                parse_interval_minutes,
            )
            default_now = True
            break
        if choice == "5":
            return None
        print("Please enter a number from 1 to 5.")

    prompt = (
        "Send first report immediately? (Y/n): "
        if default_now
        else "Send one report immediately before waiting? (y/N): "
    )
    answer = input(prompt).strip().lower()
    run_now = (answer not in ("n", "no")) if default_now else (answer in ("y", "yes"))
    return lat, lon, times, interval_minutes, run_now


def main():
    parser = argparse.ArgumentParser(description="Email weather reports via Gmail.")
    parser.add_argument("--lat", type=float)
    parser.add_argument("--lon", type=float)
    parser.add_argument("--sender", "--from", dest="sender", help="sender Gmail address")
    parser.add_argument("--to", "--receiver", dest="to", help="receiver email address(es), comma-separated")
    parser.add_argument("--at", help="daily local schedule time(s), comma-separated (e.g. 07:30 or 07:30,18:00)")
    parser.add_argument("--every", help="repeat every interval (e.g. 180, 30m, 3h)")
    parser.add_argument("--run-now", action="store_true", help="with --at, send one report immediately first")
    parser.add_argument("--inbox", action="store_true", help="answer email requests")
    args = parser.parse_args()

    if (args.lat is None) != (args.lon is None):
        parser.error("give both --lat and --lon")
    if args.at and args.every:
        parser.error("use either --at or --every, not both")
    if args.inbox and (args.at or args.every):
        parser.error("cannot combine --inbox with --at or --every")
    if args.run_now and not (args.at or args.every):
        parser.error("--run-now requires --at or --every")

    try:
        schedule_times = parse_schedule_times(args.at) if args.at else None
        interval_minutes = parse_interval_minutes(args.every) if args.every else None
        cli_coords = check_coords(args.lat, args.lon) if args.lat is not None else None

        sender = resolve_sender(args.sender)
        password = resolve_password()

        if args.inbox:
            raw_to = args.to or os.getenv("RECEIVER_EMAIL")
            inbox_recipients = parse_recipients(raw_to) if raw_to else [sender]
            print(f"Watching inbox for {sender} (reports -> {', '.join(inbox_recipients)}). Press Ctrl+C to stop.")
            while True:
                try:
                    check_inbox(sender, password, inbox_recipients)
                except (OSError, imaplib.IMAP4.abort) as error:
                    print(f"Connection problem, retrying: {error}")
                time.sleep(60)

        recipients = resolve_recipients(args.to)

        if schedule_times or interval_minutes:
            coords = cli_coords or prompt_coords("\nEnter latitude,longitude to schedule (or q to quit): ")
            if coords is None:
                return
            lat, lon = coords
            run_now = True if interval_minutes else args.run_now
            run_scheduler(
                lat, lon, sender, password, recipients,
                times=schedule_times, interval_minutes=interval_minutes, run_now=run_now,
            )
            return

        if cli_coords is not None:
            run_agent(cli_coords[0], cli_coords[1], sender, password, recipients)
            return

        print(f"\nSender: {sender} | Receiver(s): {', '.join(recipients)}")
        while True:
            entry = input("\nEnter latitude,longitude (s to schedule, r to change receiver, q to quit): ").strip()
            if entry.lower() == "q":
                return
            if entry.lower() == "r":
                recipients = resolve_recipients(use_env=False)
                print(f"Updated receiver(s): {', '.join(recipients)}")
                continue
            if entry.lower() == "s":
                plan = prompt_schedule_interactive()
                if plan is None:
                    continue
                lat, lon, times, interval_min, run_now = plan
                run_scheduler(
                    lat, lon, sender, password, recipients,
                    times=times, interval_minutes=interval_min, run_now=run_now,
                )
                return
            try:
                lat, lon = check_coords(*entry.split(","))
            except (ValueError, TypeError):
                print("Invalid input. Example: 11.0168,76.9558")
                continue
            run_once_safe(lat, lon, sender, password, recipients, continue_on_error=True)

    except (KeyboardInterrupt, EOFError):
        print("\nStopped.")
    except (smtplib.SMTPAuthenticationError, imaplib.IMAP4.error) as error:
        sys.exit(f"Gmail error: {error}\nCheck your sender address and App Password.")
    except (OSError, ValueError) as error:
        sys.exit(f"Error: {error}")


if __name__ == "__main__":
    main()
