#!/usr/bin/env python3
"""Style Compass: Python survey + mandatory MATLAB clothing processor.

THREE PROJECT FILES (keep together; do not unpack clothing_database.zip):
  outfit_app.py          This complete Python app: survey, scanner and display.
  select_clothes.m       MATLAB performs all catalog scoring and selection.
  clothing_database.zip Clothing CSV, product photos and bundled pose model.

RUN: python outfit_app.py
The browser opens http://127.0.0.1:8765 ; instructions: /help ; Ctrl+C stops it.
The basic survey/display needs only Python 3.10+ standard library.
OPTIONAL SCANNER/PNG EXPORT (Python 3.12 recommended):
  python -m pip install mediapipe==0.10.21 numpy==1.26.4 pillow==11.3.0

MATLAB ONLINE: download the request ZIP inside the app. Upload and unzip it
in MATLAB Online, then run:
  select_clothes("request.json","clothing_catalog.csv","matlab_results.json")
Download matlab_results.json and import it into this app. There is NO Python
clothing-scoring fallback and no recommendations before a valid MATLAB import.
The request/result files are generated exchange data, not extra source files.

Completed answers are stored only in process memory for one hour. The tab keeps
a temporary reference; defaults and old browser profiles cannot be exported.
The survey keeps all nine categories, profile import/export, priorities,
flexible categories, optional front/side photos/camera, manual scan edits,
height calibration, tape overrides and measurement/diagram exports.
Body measurements are context; the catalog lacks verified garment dimensions.
Fabric, era, warmth, proportion and coverage labels are explicit estimates.
Photos can show people. Crops/boards are not virtual try-ons.

No external message, account login, network ranking service or API key is used.
MATLAB/Simulink are not bundled. MATLAB code needs your own MATLAB access.
MATLAB results can be imported independently of the current survey/session.
Imported scores describe the original MATLAB request; Python does not rescore.
Product IDs, photo availability, slots and numerical result shapes are checked.
Body scan/measurement functions, MATLAB code and database are unchanged.
MATLAB runtime was unavailable when this package was prepared: run
select_clothes("selftest") and the exported request in MATLAB Online to verify.
"""

from __future__ import annotations

import argparse
import base64
from collections import OrderedDict
import colorsys
import copy
import csv
from datetime import datetime, timezone, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import importlib.util
import io
import json
import math
import os
from pathlib import Path
import re
import secrets
import sys
import tempfile
import textwrap
import threading
import time
from urllib.parse import parse_qs, urlsplit
import urllib.request
import webbrowser
import zipfile

try:  # Optional: only the Body scan step needs these packages.
    import numpy as np
    from PIL import Image, ImageDraw, ImageFont, ImageOps, UnidentifiedImageError
    IMAGING_ERROR = None
except ImportError as _error:  # The rest of the survey keeps working without them.
    np = Image = ImageDraw = ImageFont = ImageOps = UnidentifiedImageError = None
    IMAGING_ERROR = str(_error)


SCHEMA_VERSION = "4.0"
IMPORTABLE_VERSIONS = ("1.0", "2.0", "3.0", "4.0")
ERAS = ["1950s", "1960s", "1970s", "1980s", "1990s", "2000s", "2010s", "Contemporary"]
OCCASIONS = ["Everyday / class", "Work / office", "Job interview", "Date / dinner", "Party / celebration", "Wedding guest", "Formal event", "Exercise / sports", "Outdoors / travel", "Other"]
WEATHER = ["Any", "Hot", "Warm", "Mild", "Cool", "Cold"]
SEASONS = ["Any", "Spring", "Summer", "Fall", "Winter"]
CONDITIONS = ["Dry", "Rain", "Wind", "Snow"]
FITS = ["Any", "Slim", "Regular", "Relaxed", "Oversized"]
SIZES = ["Any", "XS", "S", "M", "L", "XL", "2XL", "3XL", "Custom"]
GROUPS = {
    "era": "Fashion era", "weather": "Weather & warmth", "size": "Size & fabric thickness",
    "proportion": "Visual proportion", "color": "Color & contrast", "formality": "Formality",
    "texture": "Texture & sheen", "structure": "Structure & drape", "coverage": "Coverage",
}
# Version 1.0 questions that were replaced by the body scan step.
LEGACY_FIELDS = ("measurements_cm",)

BODY_LEVELS = {"neck": "Neck", "chest": "Chest", "waist": "Waist", "abdomen": "Abdomen", "hips": "Hips"}
FORMULA_SEXES = ["", "Female", "Male"]
SCAN_SOURCES = ["photo", "camera"]
SCAN_VIEWS = ["front", "side"]
RATIO_LABELS = {
    "shoulder_hip_joint_ratio": "Shoulder / hip joint span",
    "torso_leg_ratio": "Torso / average leg length",
    "arm_torso_ratio": "Average arm / torso length",
}
BODY_LENGTH_KEYS = ("shoulder_joint_span", "hip_joint_span", "torso_length", "average_arm_length", "average_leg_length")
DEFAULT_BODY_SCAN = {
    "height_cm": None, "formula_sex": "", "front": None, "side": None,
    "tape_cm": dict.fromkeys(BODY_LEVELS),
}
DEFAULTS = {
    "occasion": "Everyday / class", "eras": ["Contemporary"], "weather": "Mild", "season": "Any",
    "conditions": [], "temperature_c": None, "warmth": 3, "size": "Any", "custom_size": "",
    "fit": "Regular", "thickness": 3, "pants_shirt_ratio": 1.6, "colors": ["#3946A3", "#E5E8F0", "#C86C4C"],
    "contrast": 0.45, "formality": 4, "roughness": 2, "sheen": 1, "rigidity": 2, "coverage": 80,
    "priorities": ["weather", "color", "formality"], "flexible_groups": [],
    "body_scan": DEFAULT_BODY_SCAN,
}
INSTALL_COMMAND = "python -m pip install mediapipe==0.10.21 numpy==1.26.4 pillow==11.3.0"


class SurveyError(ValueError):
    """A short, user-readable invalid-input message."""


def _number(value, name, low, high, integer=False):
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise SurveyError(f"{name} must be a number.")
    number = float(value)
    if not math.isfinite(number) or not low <= number <= high:
        raise SurveyError(f"{name} must be between {low} and {high}.")
    if integer and not number.is_integer():
        raise SurveyError(f"{name} must be a whole number.")
    return int(number) if integer else round(number, 6)


def _optional_number(value, name, low, high):
    return None if value is None else _number(value, name, low, high)


def _choice(value, name, options):
    if not isinstance(value, str) or value not in options:
        raise SurveyError(f"Please choose a valid {name}.")
    return value


def _choices(value, name, options, maximum=None):
    if not isinstance(value, list) or any(not isinstance(x, str) or x not in options for x in value):
        raise SurveyError(f"Please choose valid {name} options.")
    if len(value) != len(set(value)):
        raise SurveyError(f"{name} contains duplicate choices.")
    if maximum is not None and len(value) > maximum:
        raise SurveyError(f"Choose at most {maximum} {name} options.")
    return [x for x in options if x in value]


def _number_map(value, keys, name, low, high):
    """A fixed set of optional measurements; unknown values stay null, never zero."""
    if value is None:
        value = {}
    if not isinstance(value, dict) or set(value) - set(keys):
        raise SurveyError(f"{name} contains unrecognized fields.")
    labels = keys if isinstance(keys, dict) else {key: key.replace("_", " ") for key in keys}
    return {key: _optional_number(value.get(key), f"{name}: {labels[key]}", low, high) for key in keys}


def migrate_legacy_preferences(payload):
    """Accept version 1.0 profiles: drop retired questions, keep known body measurements."""
    payload = dict(payload)
    old = payload.pop("measurements_cm", None)
    if isinstance(old, dict) and any(v is not None for v in old.values()):
        body = payload.get("body_scan")
        body = copy.deepcopy(DEFAULT_BODY_SCAN if body is None else body)
        if isinstance(body, dict):
            tape = dict(body.get("tape_cm") or {})
            if body.get("height_cm") is None and old.get("height") is not None:
                body["height_cm"] = old["height"]
            for source, target in (("chest", "chest"), ("waist", "waist"), ("hip", "hips")):
                if tape.get(target) is None and old.get(source) is not None:
                    tape[target] = old[source]
            body["tape_cm"] = {**dict.fromkeys(BODY_LEVELS), **tape}
            payload["body_scan"] = body
    return payload


def _scan_summary(value, view):
    if value is None:
        return None
    measured = {"ratios", "lengths_cm", "widths_cm"} if view == "front" else {"depths_cm"}
    if not isinstance(value, dict) or set(value) - ({"source", "calibrated", "scanned_at"} | measured):
        raise SurveyError(f"The {view} scan result contains unrecognized fields.")
    calibrated = value.get("calibrated", False)
    if not isinstance(calibrated, bool):
        raise SurveyError("Scan calibration must be true or false.")
    scanned_at = value.get("scanned_at", "")
    if not isinstance(scanned_at, str) or len(scanned_at) > 40:
        raise SurveyError("The scan time must be short text.")
    result = {"source": _choice(value.get("source", "photo"), "scan source", SCAN_SOURCES),
              "calibrated": calibrated, "scanned_at": scanned_at}
    if view == "front":
        result["ratios"] = _number_map(value.get("ratios"), RATIO_LABELS, "Body ratios", 0.05, 10)
        result["lengths_cm"] = _number_map(value.get("lengths_cm"), BODY_LENGTH_KEYS, "Body lengths (cm)", 0.5, 300)
        result["widths_cm"] = _number_map(value.get("widths_cm"), BODY_LEVELS, "Front widths (cm)", 1, 200)
        centimeters = list(result["lengths_cm"].values()) + list(result["widths_cm"].values())
    else:
        result["depths_cm"] = _number_map(value.get("depths_cm"), BODY_LEVELS, "Side depths (cm)", 1, 200)
        centimeters = list(result["depths_cm"].values())
    if not calibrated and any(v is not None for v in centimeters):
        raise SurveyError("Centimeter scan values need a confirmed height scale.")
    return result


def validate_body_scan(value):
    if value is None:
        value = {}
    if not isinstance(value, dict) or set(value) - set(DEFAULT_BODY_SCAN):
        raise SurveyError("The body scan contains unrecognized fields.")
    data = copy.deepcopy(DEFAULT_BODY_SCAN)
    data.update(copy.deepcopy(value))
    return {
        "height_cm": _optional_number(data["height_cm"], "Height (cm)", 50, 250),
        "formula_sex": _choice("" if data["formula_sex"] is None else data["formula_sex"], "body-fat formula", FORMULA_SEXES),
        "front": _scan_summary(data["front"], "front"),
        "side": _scan_summary(data["side"], "side"),
        "tape_cm": _number_map(data["tape_cm"], BODY_LEVELS, "Tape measurements (cm)", 10, 300),
    }


def validate_preferences(payload):
    """Normalize a partial survey; reject unknown, invalid, or nonfinite values."""
    if not isinstance(payload, dict):
        raise SurveyError("The survey must be a JSON object.")
    payload = migrate_legacy_preferences(payload)
    if set(payload) - set(DEFAULTS):
        raise SurveyError("This profile contains unrecognized survey fields.")
    data = copy.deepcopy(DEFAULTS)
    data.update(copy.deepcopy(payload))
    for key, label, options in [
        ("occasion", "occasion", OCCASIONS), ("weather", "weather preference", WEATHER),
        ("season", "season", SEASONS), ("fit", "fit", FITS), ("size", "size", SIZES),
    ]:
        data[key] = _choice(data[key], label, options)
    data["eras"] = _choices(data["eras"], "fashion era", ERAS)
    data["conditions"] = _choices(data["conditions"], "weather conditions", CONDITIONS)
    if "Dry" in data["conditions"] and {"Rain", "Snow"}.intersection(data["conditions"]):
        raise SurveyError("Choose dry conditions or rain/snow; both cannot apply together.")
    data["priorities"] = _choices(data["priorities"], "priority", list(GROUPS), 3)
    data["flexible_groups"] = _choices(data["flexible_groups"], "flexible category", list(GROUPS))
    for key, low, high, integer in [
        ("warmth", 1, 5, True), ("thickness", 1, 5, True), ("pants_shirt_ratio", 0.5, 3.0, False),
        ("contrast", 0, 1, False), ("formality", 1, 10, True), ("roughness", 1, 5, True),
        ("sheen", 1, 5, True), ("rigidity", 1, 5, True), ("coverage", 0, 100, True),
    ]:
        data[key] = _number(data[key], key.replace("_", " "), low, high, integer)
    if data["temperature_c"] is not None:
        data["temperature_c"] = _number(data["temperature_c"], "Temperature (C)", -40, 55)
    if not isinstance(data["custom_size"], str) or len(data["custom_size"]) > 32:
        raise SurveyError("A custom size must be text of at most 32 characters.")
    data["custom_size"] = data["custom_size"].strip()
    if data["size"] == "Custom" and not data["custom_size"]:
        raise SurveyError("Enter your custom size label, or choose another size.")
    colors = data["colors"]
    if not isinstance(colors, list) or len(colors) > 4:
        raise SurveyError("Choose up to four colors.")
    if any(not isinstance(c, str) or re.fullmatch(r"#[0-9a-fA-F]{6}", c) is None for c in colors):
        raise SurveyError("Colors must use six-digit hex values such as #3946A3.")
    data["colors"] = [c.upper() for c in colors]
    data["body_scan"] = validate_body_scan(data["body_scan"])
    return data


# ---------------------------------------------------------------------------
# Body composition estimates (pure Python; no image packages needed)
# ---------------------------------------------------------------------------

def ellipse_circumference(width, depth):
    """Ramanujan's ellipse perimeter from a front width and a side depth."""
    a, b = width / 2, depth / 2
    return math.pi * (3 * (a + b) - math.sqrt((3 * a + b) * (a + 3 * b)))


def estimate_body(body):
    """Circumferences and published circumference-based body-fat equations.

    U.S. Navy (Hodgdon & Beckett, 1984), metric form:
        male:   495 / (1.0324 - 0.19077 log10(abdomen - neck) + 0.15456 log10(height)) - 450
        female: 495 / (1.29579 - 0.35004 log10(waist + hips - neck) + 0.22100 log10(height)) - 450
    Relative Fat Mass (Woolcott & Bergman, 2018):
        64 - 20 * height / waist circumference (+12 for the female equation)
    Waist-to-height ratio is reported as a plain number.
    """
    body = validate_body_scan(body)
    height, sex = body["height_cm"], body["formula_sex"]
    front = (body["front"] or {}).get("widths_cm") or {}
    side = (body["side"] or {}).get("depths_cm") or {}
    circumferences = {}
    for level in BODY_LEVELS:
        tape, width, depth = body["tape_cm"][level], front.get(level), side.get(level)
        if tape is not None:
            circumferences[level] = {"value": tape, "method": "tape"}
        elif width is not None and depth is not None:
            circumferences[level] = {"value": round(ellipse_circumference(width, depth), 1), "method": "photo"}
        else:
            circumferences[level] = {"value": None, "method": None}

    def need(levels):
        missing = []
        if not sex:
            missing.append("a body-fat formula (female or male equation)")
        if height is None:
            missing.append("your height")
        missing += [f"{BODY_LEVELS[level].lower()} circumference (side scan or tape)"
                    for level in levels if circumferences[level]["value"] is None]
        return missing

    def method(levels):
        methods = {circumferences[level]["method"] for level in levels}
        return "tape" if methods == {"tape"} else "photo" if methods == {"photo"} else "photo + tape"

    def result(label, levels, formula, unit="%", plausible=(2, 65)):
        missing = need(levels)
        entry = {"label": label, "value": None, "unit": unit, "inputs": list(levels), "method": None, "status": ""}
        if missing:
            entry["status"] = "Needs " + ", ".join(missing) + "."
            return entry
        try:
            value = formula({level: circumferences[level]["value"] for level in levels})
        except (ValueError, ZeroDivisionError):
            value = None
        if value is None or not math.isfinite(value):
            entry["status"] = "These measurements do not fit the equation. Check the guides and measurements."
        elif not plausible[0] <= value <= plausible[1]:
            entry["status"] = (f"Result outside the equation's usual range ({value:.1f}{unit}). "
                               "Check the guides, your height and measurements.")
        else:
            entry.update(value=round(value, 1 if unit == "%" else 3), method=method(levels), status="Estimate")
        return entry

    def navy(c):
        if sex == "Male":
            span = c["abdomen"] - c["neck"]
            return 495 / (1.0324 - 0.19077 * math.log10(span) + 0.15456 * math.log10(height)) - 450
        span = c["waist"] + c["hips"] - c["neck"]
        return 495 / (1.29579 - 0.35004 * math.log10(span) + 0.22100 * math.log10(height)) - 450

    navy_levels = ("neck", "abdomen") if sex == "Male" else ("neck", "waist", "hips")
    estimates = {
        "navy": result("U.S. Navy circumference equation", navy_levels, navy),
        "rfm": result("Relative Fat Mass (RFM)", ("abdomen",),
                      lambda c: 64 - 20 * height / c["abdomen"] + (12 if sex == "Female" else 0)),
    }
    # Waist-to-height ratio has no sex-specific equation, so it needs only height and waist.
    waist = circumferences["waist"]
    ratio = {"label": "Waist-to-height ratio", "value": None, "unit": "", "inputs": ["waist"], "method": None, "status": ""}
    missing = (["your height"] if height is None else []) + (
        ["waist circumference (side scan or tape)"] if waist["value"] is None else [])
    if missing:
        ratio["status"] = "Needs " + ", ".join(missing) + "."
    else:
        ratio.update(value=round(waist["value"] / height, 3), method=waist["method"], status="Estimate")
    estimates["waist_to_height"] = ratio
    percents = [estimates[key]["value"] for key in ("navy", "rfm") if estimates[key]["value"] is not None]
    notes = [
        "Estimates from published circumference equations, not a scan of body tissue or a medical measurement.",
        "Even with tape measurements these equations typically differ from laboratory methods by several percentage points.",
    ]
    if any(c["method"] == "photo" for c in circumferences.values()):
        notes.append("Photo circumferences treat each level as an ellipse from the front width and side depth. "
                     "Clothing, hair and posture usually make them larger; tape measurements are more reliable.")
    return {
        "circumferences_cm": circumferences, "estimates": estimates,
        "body_fat_percent": round(sum(percents) / len(percents), 1) if percents else None,
        "body_fat_range": [min(percents), max(percents)] if len(percents) > 1 else None,
        "notes": notes,
    }


def body_section(body):
    """The body scan block of a profile: inputs, estimates and a MATLAB-friendly row."""
    estimate = estimate_body(body)
    front, side = body["front"] or {}, body["side"] or {}
    features = [("height_cm", body["height_cm"])]
    features += [(key, (front.get("ratios") or {}).get(key)) for key in RATIO_LABELS]
    features += [(f"{key}_cm", (front.get("lengths_cm") or {}).get(key)) for key in BODY_LENGTH_KEYS]
    features += [(f"front_{level}_width_cm", (front.get("widths_cm") or {}).get(level)) for level in BODY_LEVELS]
    features += [(f"side_{level}_depth_cm", (side.get("depths_cm") or {}).get(level)) for level in BODY_LEVELS]
    features += [(f"{level}_circumference_cm", estimate["circumferences_cm"][level]["value"]) for level in BODY_LEVELS]
    features += [("navy_body_fat_percent", estimate["estimates"]["navy"]["value"]),
                 ("rfm_body_fat_percent", estimate["estimates"]["rfm"]["value"]),
                 ("body_fat_percent_mean", estimate["body_fat_percent"]),
                 ("waist_to_height_ratio", estimate["estimates"]["waist_to_height"]["value"])]
    return {
        "scanned": {"front": body["front"] is not None, "side": body["side"] is not None},
        "inputs": body, **estimate,
        "feature_names": [name for name, _ in features], "values": [value for _, value in features],
    }


def body_summary_csv(body):
    section = body_section(validate_body_scan(body))
    record = dict(zip(section["feature_names"], section["values"]))
    record["body_fat_formula"] = section["inputs"]["formula_sex"]
    for level in BODY_LEVELS:
        record[f"{level}_circumference_method"] = section["circumferences_cm"][level]["method"] or ""
    for key, entry in section["estimates"].items():
        record[f"{key}_status"] = entry["status"]
    buffer = io.StringIO(newline="")
    writer = csv.DictWriter(buffer, fieldnames=list(record))
    writer.writeheader()
    writer.writerow({key: "" if value is None else value for key, value in record.items()})
    return buffer.getvalue()


# ---------------------------------------------------------------------------
# Style preference profile
# ---------------------------------------------------------------------------

def color_features(hex_color):
    rgb = [int(hex_color[i:i + 2], 16) / 255 for i in (1, 3, 5)]
    hue, lightness, saturation = colorsys.rgb_to_hls(*rgb)
    return {
        "hex": hex_color.upper(), "hue_degrees": round(hue * 360, 5),
        "saturation": round(saturation, 6), "lightness": round(lightness, 6),
        # Saturation suppresses meaningless hue values for gray/white/black.
        "hue_x": (1 + saturation * math.cos(2 * math.pi * hue)) / 2,
        "hue_y": (1 + saturation * math.sin(2 * math.pi * hue)) / 2,
    }


def _body_card(section):
    front = section["inputs"]["front"] or {}
    parts = []
    ratio = (front.get("ratios") or {}).get("shoulder_hip_joint_ratio")
    if ratio is not None:
        parts.append(f"Shoulder/hip {ratio:.2f}")
    if section["body_fat_percent"] is not None:
        parts.append(f"≈ {section['body_fat_percent']:.0f}% body fat (estimate)")
    height = section["inputs"]["height_cm"]
    if not parts and height is not None:
        parts.append(f"Height {height:g} cm")
    tape = any(v is not None for v in section["inputs"]["tape_cm"].values())
    detail = " · ".join([
        "Front " + ("✓" if section["scanned"]["front"] else "—"),
        "Side " + ("✓" if section["scanned"]["side"] else "—"),
        "Tape " + ("✓" if tape else "—"),
    ]) + ". Projected 2D estimates; not a medical measurement."
    return " · ".join(parts) or "Not scanned", detail, bool(parts)


def build_profile(payload):
    """Return a survey record, fixed-width feature row, masks and group-balanced weights.

    This encodes preferences; it does not infer garment attributes or rank a catalog.
    Body scan results are context in profile["body"], not matching targets.
    """
    p = validate_preferences(payload)
    names, values, active, groups = [], [], [], []
    flexible = set(p["flexible_groups"])

    def add(name, value, group, enabled=True):
        names.append(name)
        values.append(round(float(value), 8))
        groups.append(group)
        active.append(bool(enabled and group not in flexible))

    for era in ERAS:
        add("era_" + era.lower(), era in p["eras"], "era", bool(p["eras"]))
    for weather in WEATHER[1:]:
        add("weather_" + weather.lower(), p["weather"] == weather, "weather", p["weather"] != "Any")
    for season in SEASONS[1:]:
        add("season_" + season.lower(), p["season"] == season, "weather", p["season"] != "Any")
    for condition in CONDITIONS:
        add("condition_" + condition.lower(), condition in p["conditions"], "weather", bool(p["conditions"]))
    add("warmth", (p["warmth"] - 1) / 4, "weather")
    add("temperature_c", ((p["temperature_c"] or 0) + 40) / 95, "weather", p["temperature_c"] is not None)
    for fit in FITS[1:]:
        add("fit_" + fit.lower(), p["fit"] == fit, "size", p["fit"] != "Any")
    add("fabric_thickness_preference", (p["thickness"] - 1) / 4, "size")
    add("pants_shirt_ratio", (p["pants_shirt_ratio"] - 0.5) / 2.5, "proportion")
    palette = [color_features(c) for c in p["colors"]]
    for slot in range(4):
        color = palette[slot] if slot < len(palette) else None
        for key in ["hue_x", "hue_y", "saturation", "lightness"]:
            add(f"palette_{slot + 1}_{key}", color[key] if color else 0, "color", color is not None)
    add("lightness_contrast", p["contrast"], "color")
    add("formality", (p["formality"] - 1) / 9, "formality")
    add("visual_roughness", (p["roughness"] - 1) / 4, "texture")
    add("visual_sheen", (p["sheen"] - 1) / 4, "texture")
    add("rigidity", (p["rigidity"] - 1) / 4, "structure")
    add("coverage", p["coverage"] / 100, "coverage")
    counts = {group: sum(flag and g == group for flag, g in zip(active, groups)) for group in GROUPS}
    group_importance = {group: (2.5 if group in p["priorities"] else 1.0) for group in GROUPS}
    total = sum(group_importance[group] for group, count in counts.items() if count)
    weights = [group_importance[g] / (counts[g] * total) if flag else 0.0 for flag, g in zip(active, groups)]
    size_label = p["custom_size"] if p["size"] == "Custom" else p["size"]
    summaries = [
        ("era", ", ".join(p["eras"]) or "Any era", "Era influences; multiple choices are welcome."),
        ("weather", f'{p["weather"]} · warmth {p["warmth"]}/5', ", ".join(p["conditions"]) or "No condition restriction"),
        ("size", f'{size_label} · {p["fit"]} fit', f'Fabric thickness preference {p["thickness"]}/5; brand sizes vary.'),
        ("proportion", f'1 : {p["pants_shirt_ratio"]:g}', "Visible shirt length : visible pants length on the same body layout."),
        ("color", f'{len(p["colors"])} preferred colors · {p["contrast"]:.0%} contrast', "Contrast is a preferred HSL lightness difference, not a harmony score."),
        ("formality", f'{p["formality"]}/10', "Your chosen dress-code target."),
        ("texture", f'Roughness {p["roughness"]}/5 · sheen {p["sheen"]}/5', "Visual texture and sheen preferences."),
        ("structure", f'{p["rigidity"]}/5', "Flowing to structured."),
        ("coverage", f'{p["coverage"]}% covered · {100 - p["coverage"]}% exposed', "Target on a fixed reference body: torso, arms and legs."),
    ]
    body = body_section(p["body_scan"])
    body_value, body_detail, body_active = _body_card(body)
    summary = [{"group": group, "label": GROUPS[group], "value": "Open to any" if group in flexible else value,
                "detail": detail, "active": any(flag and g == group for flag, g in zip(active, groups))}
               for group, value, detail in summaries]
    summary.append({"group": "body", "label": "Body scan", "value": body_value, "detail": body_detail, "active": body_active})
    return {
        "schema_version": SCHEMA_VERSION,
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "preferences": p, "palette_hsl": palette,
        "matrix": {"feature_names": names, "values": [values], "active_mask": active, "weights": weights, "groups": groups},
        "body": body,
        "summary": summary,
        "rubric_notes": [
            "Survey targets are encoded by Python; the separate MATLAB function selects garments from the database.",
            "1-5 and 1-10 scores are project rubrics, not laboratory measurements or universal standards.",
            "Thickness is a qualitative preference, not measured millimeters or fabric weight.",
            "Coverage is an approximate target on a fixed reference body, excluding face, hands and feet.",
            "Contrast is absolute HSL lightness difference from 0 to 1, not accessibility contrast or color harmony.",
            "Only active_mask=true fields should be matched; zero alone does not mean missing.",
            "Priority groups get 2.5 times a normal group's total weight. Group weights are balanced across active columns.",
            "Era/condition arrays mean acceptable choices; MATLAB matching should handle tags as sets.",
            "Palette entries are an unordered preference set. MATLAB matching should compare to the nearest preferred color, not align palette slots blindly.",
            "CSV is the normalized target row only. JSON also preserves masks, weights, original answers, units and body scan results.",
            "Body scan values are context in profile.body, not matching targets, and carry no matrix weight. Unknown values are null.",
            "Body ratios and widths are 2D projections from one photo per view. Camera angle, posture and clothing change them.",
            "Photo circumferences assume an elliptical cross-section from front width and side depth. Tape measurements override them.",
            "Body-fat values use the U.S. Navy circumference equations and Relative Fat Mass. They are estimates, not medical measurements.",
        ],
    }


def matrix_csv(profile):
    buffer = io.StringIO(newline="")
    writer = csv.writer(buffer)
    writer.writerow(profile["matrix"]["feature_names"])
    writer.writerows(profile["matrix"]["values"])
    return buffer.getvalue()


def public_config():
    return {"defaults": DEFAULTS, "eras": ERAS, "occasions": OCCASIONS, "weather": WEATHER,
            "seasons": SEASONS, "conditions": CONDITIONS, "fits": FITS, "sizes": SIZES, "groups": GROUPS,
            "body": {"levels": BODY_LEVELS, "ratios": RATIO_LABELS, "install": INSTALL_COMMAND,
                     "landmarks": {name: abbr for name, (_, abbr) in LANDMARKS.items()}}}


# ---------------------------------------------------------------------------
# Body scan: pose landmarks, proportions and visible outline (from Body Ratio app)
# ---------------------------------------------------------------------------

MODEL_URL = (
    "https://storage.googleapis.com/mediapipe-models/pose_landmarker/"
    "pose_landmarker_full/float16/latest/pose_landmarker_full.task"
)
MODEL_NAME = "pose_landmarker_full.task"
MAX_UPLOAD_BYTES = 20 * 1024 * 1024
MAX_LIVE_BYTES = 2 * 1024 * 1024
MAX_IMAGE_PIXELS = 25_000_000
MAX_IMAGE_EDGE = 1800
LIVE_IMAGE_EDGE = 960
_FONT_CACHE = threading.local()
_MODEL_LOCK = threading.Lock()

# L/R mean the person's anatomical left/right, not the viewer's left/right.
LANDMARKS = {
    "left_shoulder": (11, "LS"), "right_shoulder": (12, "RS"),
    "left_elbow": (13, "LE"), "right_elbow": (14, "RE"),
    "left_wrist": (15, "LW"), "right_wrist": (16, "RW"),
    "left_hip": (23, "LH"), "right_hip": (24, "RH"),
    "left_knee": (25, "LK"), "right_knee": (26, "RK"),
    "left_ankle": (27, "LA"), "right_ankle": (28, "RA"),
}
COLORS = {
    "shoulders": "#0096C7", "hips": "#D1498E", "torso": "#E58B16",
    "legs": "#37A36A", "arms": "#8875D1", "unreliable": "#A5A5A5",
}
LENGTH_LABELS = {
    "shoulder_joint_span_px": "Shoulder joint span",
    "hip_joint_span_px": "Hip joint span",
    "torso_length_px": "Torso length",
    "left_upper_arm_length_px": "Left upper arm (shoulder to elbow)",
    "right_upper_arm_length_px": "Right upper arm (shoulder to elbow)",
    "left_forearm_length_px": "Left forearm (elbow to wrist)",
    "right_forearm_length_px": "Right forearm (elbow to wrist)",
    "left_arm_length_px": "Left whole arm",
    "right_arm_length_px": "Right whole arm",
    "average_arm_length_px": "Average whole arm",
    "left_thigh_length_px": "Left thigh (hip to knee)",
    "right_thigh_length_px": "Right thigh (hip to knee)",
    "left_shin_length_px": "Left shin (knee to ankle)",
    "right_shin_length_px": "Right shin (knee to ankle)",
    "left_leg_length_px": "Left whole leg",
    "right_leg_length_px": "Right whole leg",
    "average_leg_length_px": "Average whole leg",
}
# The same segment definitions drive the diagram and the numeric length table.
SEGMENTS = [
    ("left_shoulder", "right_shoulder", "shoulders", "shoulder_joint_span_px"),
    ("left_hip", "right_hip", "hips", "hip_joint_span_px"),
    *[(f"{side}_shoulder", f"{side}_elbow", "arms", f"{side}_upper_arm_length_px") for side in ("left", "right")],
    *[(f"{side}_elbow", f"{side}_wrist", "arms", f"{side}_forearm_length_px") for side in ("left", "right")],
    *[(f"{side}_hip", f"{side}_knee", "legs", f"{side}_thigh_length_px") for side in ("left", "right")],
    *[(f"{side}_knee", f"{side}_ankle", "legs", f"{side}_shin_length_px") for side in ("left", "right")],
]
OUTLINE_LEVELS = BODY_LEVELS
OUTLINE_COLORS = {"neck": "#7A5AF8", "chest": "#0096C7", "waist": "#37A36A", "abdomen": "#E58B16", "hips": "#D1498E"}
TORSO_GUIDE_FRACTIONS = {"chest": 0.24, "waist": 0.56, "abdomen": 0.80, "hips": 0.98}


def body_status():
    """Whether the scanner can run here; the survey works either way."""
    message = ("Install the body-scan packages into the Python environment that runs this app, "
               "then restart it:")
    if IMAGING_ERROR or importlib.util.find_spec("mediapipe") is None:
        if sys.version_info >= (3, 13):
            message = ("MediaPipe 0.10.21 needs Python 3.9-3.12. Start the app with a Python 3.12 "
                       "environment (for example your .venv) that has these packages:")
        return {"available": False, "model_ready": False, "message": message, "install": INSTALL_COMMAND}
    return {"available": True, "model_ready": find_model() is not None,
            "message": "Body scanner ready.", "install": INSTALL_COMMAND}


def load_photo(raw: bytes):
    """Orient a photo correctly, constrain processing size, and drop metadata."""
    if not raw or len(raw) > MAX_UPLOAD_BYTES:
        raise ValueError("Choose a photo smaller than 20 MB.")
    try:
        with Image.open(io.BytesIO(raw)) as source:
            if source.width * source.height > MAX_IMAGE_PIXELS:
                raise ValueError("This photo is too large. Use a photo under 25 megapixels.")
            oriented = ImageOps.exif_transpose(source)
            # Composite transparency onto white, rather than interpreting it as black.
            rgba = oriented.convert("RGBA")
            image = Image.new("RGB", rgba.size, "white")
            image.paste(rgba, mask=rgba.getchannel("A"))
            image.thumbnail((MAX_IMAGE_EDGE, MAX_IMAGE_EDGE), Image.Resampling.LANCZOS)
            return image
    except (UnidentifiedImageError, OSError, Image.DecompressionBombError) as error:
        raise ValueError("That file could not be read as a photo. Try a JPG, PNG or WebP.") from error


def _model_candidates():
    path=globals().get("MODEL_CACHE_PATH")
    return [path] if path is not None else []


def find_model():
    supplied=os.environ.get("BODY_RATIO_MODEL")
    if supplied:
        path=Path(supplied).expanduser()
        return path if path.is_file() and zipfile.is_zipfile(path) else None
    return next((path for path in _model_candidates() if path.is_file()),None)


def ensure_model():
    model=find_model()
    if model is None:
        raise RuntimeError("The bundled pose model is unavailable. Start outfit_app.py with clothing_database.zip beside it.")
    return model


def landmark_rows(landmarks, size: tuple[int, int]) -> list[dict]:
    """Convert either still-image or tracked video landmarks into editable pixels."""
    width, height = size
    rows = []
    for name, (index, _) in LANDMARKS.items():
        point = landmarks[index]
        rows.append({
            "landmark": name,
            "x_px": round(float(point.x) * width, 2),
            "y_px": round(float(point.y) * height, 2),
            "visibility": round(float(point.visibility or 0.0), 3),
            "presence": round(float(point.presence or 0.0), 3),
            "manually_checked": False,
        })
    return rows


def head_points(landmarks, size: tuple[int, int]) -> dict:
    """Face reference heights, used only to place the default neck guide."""
    height = size[1]
    y = lambda index: round(float(landmarks[index].y) * height, 2)
    return {"nose_y": y(0), "mouth_y": round((y(9) + y(10)) / 2, 2), "ear_y": round((y(7) + y(8)) / 2, 2)}


class PoseEngine:
    """Cached MediaPipe detectors. Locks keep each native detector single-threaded."""

    def __init__(self):
        self._photo_lock = threading.Lock()
        self._live_lock = threading.Lock()
        self._photo = None
        self._live = None
        self._last_timestamp = -1
        self._mp = None

    def _options(self, video: bool):
        if self._mp is None:
            if IMAGING_ERROR:
                raise RuntimeError(f"The body scanner needs NumPy and Pillow. Run: {INSTALL_COMMAND}")
            try:
                import mediapipe as mp
            except ImportError as error:
                raise RuntimeError(f"The body scanner needs MediaPipe. Run: {INSTALL_COMMAND}") from error
            self._mp = mp
        mp = self._mp
        options = dict(
            base_options=mp.tasks.BaseOptions(model_asset_path=str(ensure_model())),
            running_mode=mp.tasks.vision.RunningMode.VIDEO if video else mp.tasks.vision.RunningMode.IMAGE,
            # Two permits rejecting a group photo instead of silently choosing a person.
            num_poses=2,
            min_pose_detection_confidence=0.5,
            min_pose_presence_confidence=0.5,
            output_segmentation_masks=not video,
        )
        if video:
            options["min_tracking_confidence"] = 0.5
        return mp.tasks.vision.PoseLandmarkerOptions(**options)

    def _image(self, image):
        return self._mp.Image(image_format=self._mp.ImageFormat.SRGB, data=np.asarray(image).copy())

    def detect_photo(self, image) -> dict:
        """Landmarks, face reference heights and the person mask for one still image."""
        with self._photo_lock:
            if self._photo is None:
                self._photo = self._mp_landmarker(video=False)
            result = self._photo.detect(self._image(image))
            if not result.pose_landmarks:
                raise ValueError("No person detected. Try a clear, full-body photo of one person.")
            if len(result.pose_landmarks) > 1:
                raise ValueError("More than one person was detected. Use a photo of one person.")
            mask = None
            if result.segmentation_masks:
                mask = np.squeeze(result.segmentation_masks[0].numpy_view()).astype(np.float32).copy()
            landmarks = result.pose_landmarks[0]
            return {"rows": landmark_rows(landmarks, image.size), "head": head_points(landmarks, image.size), "mask": mask}

    def detect_live(self, image) -> dict:
        """Tracked landmarks for one camera frame; no mask, to stay fast."""
        with self._live_lock:
            try:
                if self._live is None:
                    self._live = self._mp_landmarker(video=True)
                # Strictly increasing timestamps are required by VIDEO mode.
                timestamp = max(int(time.monotonic() * 1000), self._last_timestamp + 1)
                self._last_timestamp = timestamp
                result = self._live.detect_for_video(self._image(image), timestamp)
            except Exception:
                self._close_live()
                raise
            if len(result.pose_landmarks) == 1:
                return {"rows": landmark_rows(result.pose_landmarks[0], image.size), "message": "Tracking one person"}
            return {"rows": [], "message": "No person detected. Step back so your full body is visible."
                    if not result.pose_landmarks else "Multiple people detected. Keep one person in the camera view."}

    def _mp_landmarker(self, video):
        options = self._options(video)
        return self._mp.tasks.vision.PoseLandmarker.create_from_options(options)

    def _close_live(self):
        if self._live is not None:
            try:
                self._live.close()
            finally:
                self._live = None
                self._last_timestamp = -1

    def close(self):
        with self._live_lock:
            self._close_live()
        with self._photo_lock:
            if self._photo is not None:
                self._photo.close()
                self._photo = None


ENGINE = PoseEngine()


def calculate_ratios(rows: list[dict], size: tuple[int, int], threshold: float) -> dict:
    """Suppress each ratio unless every point required for it is usable."""
    width, height = size
    points, problems = {}, {}
    for row in rows:
        name = row["landmark"]
        try:
            x, y = float(row["x_px"]), float(row["y_px"])
            if not (math.isfinite(x) and math.isfinite(y) and 0 <= x < width and 0 <= y < height):
                raise ValueError
        except (TypeError, ValueError):
            problems[name] = "outside image or missing coordinates"
            continue
        if not row.get("manually_checked", False):
            score = min(float(row.get("visibility", 0)), float(row.get("presence", 0)))
            if not math.isfinite(score) or score < threshold:
                problems[name] = "low visibility/presence; review this point"
                continue
        points[name] = np.array([x, y], dtype=float)
    for name in LANDMARKS:
        if name not in points and name not in problems:
            problems[name] = "missing point"

    def distance(a: str, b: str):
        if a not in points or b not in points:
            return None
        value = float(np.linalg.norm(points[a] - points[b]))
        return value if value > 1 else None

    def limb(side: str, start: str, middle: str, end: str):
        a, b = distance(f"{side}_{start}", f"{side}_{middle}"), distance(f"{side}_{middle}", f"{side}_{end}")
        return None if a is None or b is None else a + b

    def mean_pair(a, b):
        return None if a is None or b is None else (a + b) / 2

    torso = None
    core = ["left_shoulder", "right_shoulder", "left_hip", "right_hip"]
    if all(name in points for name in core):
        shoulder_mid = (points[core[0]] + points[core[1]]) / 2
        hip_mid = (points[core[2]] + points[core[3]]) / 2
        torso = float(np.linalg.norm(shoulder_mid - hip_mid))
    lengths = {
        "shoulder_joint_span_px": distance("left_shoulder", "right_shoulder"),
        "hip_joint_span_px": distance("left_hip", "right_hip"),
        "torso_length_px": torso,
        "average_leg_length_px": mean_pair(limb("left", "hip", "knee", "ankle"), limb("right", "hip", "knee", "ankle")),
        "average_arm_length_px": mean_pair(limb("left", "shoulder", "elbow", "wrist"), limb("right", "shoulder", "elbow", "wrist")),
    }
    required_points = {
        "shoulder_joint_span_px": core[:2], "hip_joint_span_px": core[2:],
        "torso_length_px": core,
        "average_leg_length_px": [f"{side}_{part}" for side in ("left", "right") for part in ("hip", "knee", "ankle")],
        "average_arm_length_px": [f"{side}_{part}" for side in ("left", "right") for part in ("shoulder", "elbow", "wrist")],
    }
    for a, b, _, length_name in SEGMENTS:
        lengths[length_name] = distance(a, b)
        required_points[length_name] = [a, b]
    for side in ("left", "right"):
        lengths[f"{side}_arm_length_px"] = limb(side, "shoulder", "elbow", "wrist")
        lengths[f"{side}_leg_length_px"] = limb(side, "hip", "knee", "ankle")
        required_points[f"{side}_arm_length_px"] = [f"{side}_{part}" for part in ("shoulder", "elbow", "wrist")]
        required_points[f"{side}_leg_length_px"] = [f"{side}_{part}" for part in ("hip", "knee", "ankle")]
    # Overlapping points do not represent a meaningful measured body segment.
    lengths = {key: value if value is not None and value > 1 else None for key, value in lengths.items()}
    length_statuses = {}
    for key, value in lengths.items():
        missing = [name for name in required_points[key] if name not in points]
        length_statuses[key] = ("Review points: " + ", ".join(missing)) if missing else (
            "available" if value is not None else "Review overlapping points"
        )
    definitions = {
        "shoulder_hip_joint_ratio": ("shoulder_joint_span_px", "hip_joint_span_px", core),
        "torso_leg_ratio": ("torso_length_px", "average_leg_length_px", core + ["left_knee", "right_knee", "left_ankle", "right_ankle"]),
        "arm_torso_ratio": ("average_arm_length_px", "torso_length_px", core + ["left_elbow", "right_elbow", "left_wrist", "right_wrist"]),
    }
    ratios, statuses = {}, {}
    for name, (numerator, denominator, required) in definitions.items():
        missing = [p for p in required if p not in points]
        a, b = lengths[numerator], lengths[denominator]
        if missing:
            ratios[name] = None
            statuses[name] = "Review points: " + ", ".join(missing)
        elif a is None or b is None or a <= 1 or b <= 1:
            ratios[name] = None
            statuses[name] = "Review overlapping or degenerate points"
        else:
            ratios[name] = a / b
            statuses[name] = "available"
    return {"ratios": ratios, "lengths": lengths, "length_statuses": length_statuses,
            "statuses": statuses, "points": points, "problems": problems}


def make_length_scale(measurements: dict, unit: str = "px", *, known_height=None,
                      head_y=None, sole_y=None, confirmed=False, image_height=None) -> dict:
    """A physical unit is usable only after explicit, valid height calibration."""
    if unit not in ("px", "u", "cm", "in"):
        raise ValueError("Choose px, u, cm, or in.")
    scale = {"unit": unit, "factor": None, "method": "height_scaled" if unit in ("cm", "in") else unit,
             "known_height": known_height, "head_y": head_y, "sole_y": sole_y,
             "confirmed": bool(confirmed), "status": "Add and confirm the height scale"}
    if unit == "px":
        scale.update(factor=1.0, method="pixel_distances", status="available")
    elif unit == "u":
        torso = measurements["lengths"].get("torso_length_px")
        if torso is not None and math.isfinite(torso) and torso > 1:
            scale.update(factor=1.0 / torso, method="torso_equals_one", status="available")
        else:
            scale["status"] = "Review the torso points to define one unit"
    elif known_height is None:
        scale["status"] = "Enter your height to see centimeters or inches."
    elif not confirmed:
        scale["status"] = "Check the head-top and soles guides, then confirm them."
    else:
        try:
            height, top, bottom = float(known_height), float(head_y), float(sole_y)
            if not all(math.isfinite(v) for v in (height, top, bottom)) or height <= 0 or bottom - top <= 1:
                raise ValueError
            if image_height is None or not (0 <= top < bottom < image_height):
                raise ValueError
            scale.update(factor=height / (bottom - top), status="available")
        except (TypeError, ValueError):
            scale["status"] = "Put the head-top guide above the soles guide."
    return scale


def converted_length(value, scale: dict):
    factor = scale["factor"]
    return None if value is None or factor is None else value * factor


def format_length(value, scale: dict) -> str:
    converted = converted_length(value, scale)
    if converted is None:
        return "Needs scale" if value is not None and scale["factor"] is None else "Needs review"
    decimals = 2 if scale["unit"] == "u" else 1
    return f"{converted:.{decimals}f} {scale['unit']}"


def font(size: int, bold: bool = False):
    # Each server thread keeps its own FreeType objects rather than sharing mutable faces.
    if not hasattr(_FONT_CACHE, "fonts"):
        _FONT_CACHE.fonts = {}
    key = (size, bold)
    if key in _FONT_CACHE.fonts:
        return _FONT_CACHE.fonts[key]
    for name in (["DejaVuSans-Bold.ttf", "arialbd.ttf"] if bold else ["DejaVuSans.ttf", "arial.ttf"]):
        try:
            result = ImageFont.truetype(name, size)
            _FONT_CACHE.fonts[key] = result
            return result
        except OSError:
            pass
    result = ImageFont.load_default(size=size)
    _FONT_CACHE.fonts[key] = result
    return result


def draw_height_guides(image, scale: dict):
    """Draw the user's explicitly placed height references, not inferred head points."""
    result = image.copy()
    if scale["unit"] not in ("cm", "in"):
        return result
    draw = ImageDraw.Draw(result)
    color = "#007B8A" if scale["factor"] is not None else "#B56B00"
    for key, label in (("head_y", "HEAD TOP"), ("sole_y", "SOLES / FLOOR")):
        value = scale.get(key)
        if value is None or not math.isfinite(float(value)) or not (0 <= value < image.height):
            continue
        y = int(value)
        draw.line((0, y, image.width - 1, y), fill=color, width=2)
        ty = y + 4 if y < image.height / 2 else y - 23
        ty = max(0, min(ty, image.height - 21))
        text = f"{label}: y={y}"
        box = draw.textbbox((5, ty), text, font=font(14, True))
        draw.rectangle((1, ty, min(image.width - 1, box[2] + 5), ty + 21), fill=color)
        draw.text((5, ty + 1), text, font=font(14, True), fill="white")
    return result


def draw_diagram(image, rows: list[dict], measurements: dict, scale: dict | None = None,
                 show_length_labels: bool = True):
    """Draw over the supplied photo; no generative image editing is involved."""
    # Reserve a separate readable panel so text does not obscure the person's body.
    scale = scale or make_length_scale(measurements)
    panel_width, header, footer = 440, 76, 64
    canvas_height = max(image.height, 950) + header + footer
    canvas = Image.new("RGB", (image.width + panel_width, canvas_height), "#F5F7FA")
    canvas.paste(draw_height_guides(image, scale), (0, header))
    draw = ImageDraw.Draw(canvas)
    draw.text((20, 18), "STYLE COMPASS · BODY RATIOS", font=font(26, True), fill="#172A3A")
    draw.text((20, 50), f"Estimated 2D proportions and lengths | units: {scale['unit']}", font=font(15), fill="#52616F")
    points = measurements["points"]
    placed_labels = []
    pending_labels = []
    # Keep length badges clear of the existing LS/LE/LW/etc. point names.
    for row in rows:
        try:
            px, py = float(row["x_px"]), float(row["y_px"])
        except (TypeError, ValueError):
            continue
        if not (math.isfinite(px) and math.isfinite(py) and 0 <= px < image.width and 0 <= py < image.height):
            continue
        point_box = draw.textbbox((0, 0), LANDMARKS[row["landmark"]][1], font=font(13, True))
        tag_width = point_box[2] - point_box[0]
        tx = min(max(3, px + 8), max(3, image.width - tag_width - 8))
        ty = min(max(header + 3, py + header - 17), header + image.height - 22)
        placed_labels.append((tx - 3, ty - 2, tx + tag_width + 3, ty + 19))

    def shifted(point):
        return (float(point[0]), float(point[1]) + header)

    def line(a, b, color, length_key):
        draw.line([shifted(a), shifted(b)], fill="#172A3A", width=7)
        draw.line([shifted(a), shifted(b)], fill=color, width=4)
        value = measurements["lengths"].get(length_key)
        if not show_length_labels or converted_length(value, scale) is None:
            return
        label = format_length(value, scale)
        label_font = font(14, True)
        box = draw.textbbox((0, 0), label, font=label_font)
        label_width, label_height = box[2] - box[0] + 12, 24
        if label_width >= image.width:
            return
        start, end = np.asarray(a, dtype=float), np.asarray(b, dtype=float)
        middle, direction = (start + end) / 2, end - start
        normal = np.array([-direction[1], direction[0]]) / max(float(np.linalg.norm(direction)), 1.0)
        candidates = []
        for offset in (18, -18, 36, -36, 54, -54):
            center = middle + normal * offset
            left = max(1, min(float(center[0]) - label_width / 2, image.width - label_width - 1))
            top = max(header + 1, min(float(center[1]) + header - label_height / 2, header + image.height - label_height - 1))
            rect = (left, top, left + label_width, top + label_height)
            overlap = sum(max(0, min(rect[2], r[2]) - max(rect[0], r[0])) *
                          max(0, min(rect[3], r[3]) - max(rect[1], r[1])) for r in placed_labels)
            candidates.append((overlap + abs(offset) * 0.01, rect))
        _, rect = min(candidates, key=lambda candidate: candidate[0])
        placed_labels.append(rect)
        pending_labels.append((rect, label, label_font))

    for a, b, color, length_key in SEGMENTS:
        if a in points and b in points:
            line(points[a], points[b], COLORS[color], length_key)
    core = ("left_shoulder", "right_shoulder", "left_hip", "right_hip")
    if all(p in points for p in core):
        line((points[core[0]] + points[core[1]]) / 2, (points[core[2]] + points[core[3]]) / 2,
             COLORS["torso"], "torso_length_px")

    # Draw numbers after every segment so later lines cannot cross through text.
    for rect, label, label_font in pending_labels:
        draw.rounded_rectangle(rect, radius=4, fill="#172A3A", outline="white", width=1)
        draw.text((rect[0] + 6, rect[1] + 3), label, font=label_font, fill="white")

    for row in rows:
        try:
            x, y = float(row["x_px"]), float(row["y_px"])
        except (TypeError, ValueError):
            continue
        if not (math.isfinite(x) and math.isfinite(y) and 0 <= x < image.width and 0 <= y < image.height):
            continue
        y += header
        good = row["landmark"] in points
        color = "#FFFFFF" if good else COLORS["unreliable"]
        draw.ellipse((x - 5, y - 5, x + 5, y + 5), fill=color, outline="#172A3A", width=2)
        label = LANDMARKS[row["landmark"]][1]
        label_font = font(13, True)
        box = draw.textbbox((0, 0), label, font=label_font)
        tx = min(max(3, x + 8), max(3, image.width - (box[2] - box[0]) - 8))
        ty = min(max(header + 3, y - 17), header + image.height - 22)
        draw.text((tx, ty), label, font=label_font, fill="white", stroke_width=2, stroke_fill="#172A3A")

    x, y = image.width + 22, header + 18
    draw.text((x, y), "ESTIMATED RATIOS", font=font(21, True), fill="#172A3A")
    y += 42
    for name, label in RATIO_LABELS.items():
        value = measurements["ratios"][name]
        draw.text((x, y), label, font=font(17), fill="#52616F")
        draw.text((x, y + 27), f"{value:.3f}" if value is not None else "Needs point review", font=font(28, True), fill="#172A3A")
        y += 75
    draw.text((x, y), "BODY PART LENGTHS", font=font(18, True), fill="#172A3A")
    y += 36
    for key in ("shoulder_joint_span_px", "hip_joint_span_px", "torso_length_px",
                "average_arm_length_px", "average_leg_length_px"):
        draw.text((x, y), LENGTH_LABELS[key], font=font(16), fill="#52616F")
        draw.text((x + 230, y), format_length(measurements["lengths"].get(key), scale),
                  font=font(16, True), fill="#172A3A")
        y += 29
    scale_note = {"px": "Pixel distances in this processed photo.",
                  "u": "Relative units: torso = 1.00 u.",
                  "cm": "Approximate cm, scaled using known height.",
                  "in": "Approximate inches, scaled using known height."}[scale["unit"]]
    if scale["factor"] is None:
        scale_note = "Physical scale pending." if scale["unit"] in ("cm", "in") else "Torso points need review to define a unit."
    draw.text((x, y + 4), scale_note, font=font(15), fill="#52616F")
    y += 46
    draw.text((x, y), "DIAGRAM LEGEND", font=font(18, True), fill="#172A3A")
    y += 35
    for label, color in [("Shoulder joint span", "shoulders"), ("Hip joint span", "hips"), ("Torso midpoint distance", "torso"), ("Leg segments", "legs"), ("Arm segments", "arms")]:
        draw.line((x, y + 8, x + 26, y + 8), fill=COLORS[color], width=5)
        draw.text((x + 38, y - 2), label, font=font(17), fill="#172A3A")
        y += 29
    draw.multiline_text((x, y + 12), "L/R = person's left/right\nHip span uses joints, not outer edges.\nLeg = hip-knee + knee-ankle.\nArm = shoulder-elbow + elbow-wrist.", font=font(15), fill="#52616F", spacing=8)
    footer_text = "Photo-based estimates only. Camera angle, posture, and clothing affect results. cm/in values require height calibration."
    draw.multiline_text((20, canvas.height - 49), textwrap.fill(footer_text, width=max(40, int((canvas.width - 40) / 8))),
                        font=font(15), fill="#52616F", spacing=5)
    return canvas


def outline_centers(points: dict, view: str) -> tuple:
    """Side views may have only the near-side shoulder and hip visible."""
    centers = []
    for part in ("shoulder", "hip"):
        available = [points[f"{side}_{part}"] for side in ("left", "right") if f"{side}_{part}" in points]
        if len(available) < (2 if view == "front" else 1):
            return None, None
        centers.append(np.mean(available, axis=0))
    return tuple(centers)


def default_guides(measurements: dict, head: dict | None, size: tuple[int, int], view: str) -> dict:
    """Starting neck/chest/waist/abdomen/hip levels from the pose; the user adjusts them."""
    shoulder, hip = outline_centers(measurements["points"], view)
    if shoulder is None or hip[1] - shoulder[1] < 20:
        start, span = size[1] * 0.22, size[1] * 0.42
    else:
        start, span = float(shoulder[1]), float(hip[1] - shoulder[1])
    mouth = (head or {}).get("mouth_y")
    neck = start - 0.35 * (start - mouth) if mouth is not None and mouth < start - 10 else start - 0.12 * span
    values = [neck] + [start + fraction * span for fraction in TORSO_GUIDE_FRACTIONS.values()]
    result, previous = {}, -10
    for key, value in zip(OUTLINE_LEVELS, values):
        value = int(min(max(round(value), previous + 5, 2), size[1] - 3))
        result[key] = previous = value
    return result


def default_height_guides(mask, rows: list[dict], size: tuple[int, int]) -> dict:
    """Head-top and soles from the person outline, or a rough pose estimate."""
    width, height = size
    if mask is not None and np.shape(mask) == (height, width):
        filled = np.flatnonzero((np.asarray(mask) >= 0.5).sum(axis=1) >= 2)
        if filled.size >= 10:
            top, bottom = int(filled[0]), int(filled[-1])
            notes = []
            if top <= 2:
                notes.append("The head may be cropped at the top of the photo; the height scale needs the whole body.")
            if bottom >= height - 3:
                notes.append("The feet may be cropped at the bottom of the photo; the height scale needs the whole body.")
            return {"head_y": top, "sole_y": max(bottom, top + 2), "source": "outline", "notes": notes}
    ys = {row["landmark"]: float(row["y_px"]) for row in rows}
    shoulder = (ys["left_shoulder"] + ys["right_shoulder"]) / 2
    hip = (ys["left_hip"] + ys["right_hip"]) / 2
    ankle = max(ys["left_ankle"], ys["right_ankle"])
    top = int(min(max(0, shoulder - 0.6 * max(hip - shoulder, 1)), height - 3))
    bottom = int(min(max(ankle + 0.04 * (ankle - top), top + 2), height - 1))
    return {"head_y": top, "sole_y": bottom, "source": "pose",
            "notes": ["No person outline was available; the head and soles guides are rough. Move them to the head top and soles."]}


def mask_span(mask, y: int, center_x: float) -> tuple:
    """Measure the connected foreground run at the torso, excluding detached arms.

    Median edges across a five-row band reduce single-row noise. If small changes
    to the mask cutoff move the edges substantially, leave the span unavailable.
    Mask probabilities describe segmentation, not body-measurement accuracy.
    """
    height, width = mask.shape
    x = int(round(center_x))
    if not (2 <= y < height - 2 and 0 <= x < width):
        return None, "Guide or torso center is outside the usable image."

    def run(row, cutoff):
        foreground = row >= cutoff
        if not foreground[x]:
            return None
        changes = np.diff(np.r_[False, foreground, False].astype(np.int8))
        starts, ends = np.flatnonzero(changes == 1), np.flatnonzero(changes == -1) - 1
        index = np.flatnonzero((starts <= x) & (ends >= x))[0]
        return float(starts[index]), float(ends[index])

    spans = [run(mask[row], 0.5) for row in range(y - 2, y + 3)]
    if any(span is None for span in spans):
        return None, "The outline is missing or broken at this guide."
    left, right = np.median(spans, axis=0)
    if left <= 1 or right >= width - 2:
        return None, "Outline touches the image edge; step back or use an uncropped photo."
    if right - left < 6:
        return None, "Outline is too small to measure at this guide."
    if max(abs(np.asarray(spans) - [left, right]).ravel()) > max(4, (right - left) * 0.10):
        return None, "Outline changes sharply near this guide; move the guide to a clear level."
    for cutoff in (0.35, 0.65):
        alternative = run(mask[y], cutoff)
        if alternative is None or max(abs(np.array(alternative) - [left, right])) > max(4, (right - left) * 0.10):
            return None, "The segmentation edge is unclear at this guide."
    return (float(left), float(right)), "Available — check guide and clothing outline."


def arm_overlaps_guide(points: dict, y: int, left: float, right: float, view: str = "front") -> bool:
    """Reject spans whose connected silhouette may include a tracked arm.

    Front view: any arm crossing between the edges merges with the torso outline.
    Side view: an arm hanging inside the torso depth leaves the outline unchanged,
    so only an arm close to the front or back edge is rejected.
    """
    margin = 0.0 if view == "front" else 0.18 * (right - left)
    for side in ("left", "right"):
        for first, second in (("shoulder", "elbow"), ("elbow", "wrist")):
            a, b = points.get(f"{side}_{first}"), points.get(f"{side}_{second}")
            if a is None or b is None or not min(a[1], b[1]) - 2 <= y <= max(a[1], b[1]) + 2:
                continue
            if abs(b[1] - a[1]) < 1:
                if max(min(a[0], b[0]), left) < min(max(a[0], b[0]), right):
                    return True
            else:
                fraction = np.clip((y - a[1]) / (b[1] - a[1]), 0, 1)
                x = a[0] + fraction * (b[0] - a[0])
                if view == "front" and left <= x <= right:
                    return True
                if view == "side" and (left - margin <= x <= left + margin or right - margin <= x <= right + margin):
                    return True
    return False


def analyze_outline(mask, measurements: dict, head: dict | None, size: tuple[int, int],
                    guides: dict, view: str = "front") -> dict:
    """Projected clothed-outline spans at the guide levels; never infers body tissue."""
    result = {
        "view": view, "axis": "width" if view == "front" else "depth",
        "status": "Not scanned", "notes": [], "guides": dict(guides),
        "sections": {key: {"span_px": None, "edges": None, "status": "Scan the visible outline first."}
                     for key in OUTLINE_LEVELS},
        "ratios": {"waist_chest": None, "waist_hips": None, "chest_hips": None, "abdomen_waist": None},
    }

    def unavailable(message):
        result["status"] = "Needs review"
        result["notes"].append(message)
        for section in result["sections"].values():
            section["status"] = message
        return result

    if mask is None:
        return unavailable("No person outline was returned. Try scanning again with a clearer photo.")
    mask = np.asarray(mask)
    if mask.shape != (size[1], size[0]) or not np.isfinite(mask).all():
        return unavailable("No usable person outline. Try scanning again with a clearer photo.")
    points = measurements["points"]
    shoulder, hip = outline_centers(points, view)
    if shoulder is None:
        return unavailable("Review shoulder and hip points. Front view needs both sides; side view needs one visible shoulder and hip.")
    torso_height = float(hip[1] - shoulder[1])
    if torso_height < max(30, size[1] * 0.08) or abs(hip[0] - shoulder[0]) > torso_height * 0.25:
        return unavailable("Use an upright torso with shoulders above hips. Leaning or bending obscures outline comparisons.")
    # A capture filter for neutral standing photos, not a posture assessment.
    for side in ("left", "right"):
        leg = [points.get(f"{side}_{part}") for part in ("hip", "knee", "ankle")]
        if all(point is not None for point in leg):
            upper, lower = leg[0] - leg[1], leg[2] - leg[1]
            denominator = float(np.linalg.norm(upper) * np.linalg.norm(lower))
            if denominator > 1:
                angle = math.degrees(math.acos(float(np.clip(np.dot(upper, lower) / denominator, -1, 1))))
                if angle < 155:
                    return unavailable("Use a neutral standing photo with legs straight. A bent-leg pose changes the hip and abdomen outline.")
    if view == "front":
        for part in ("shoulder", "hip"):
            a, b = points[f"left_{part}"], points[f"right_{part}"]
            if abs(a[0] - b[0]) < torso_height * 0.20:
                return unavailable("Front view needs a straight-on photo with both shoulders and hips visible. Choose Side view for a side photo.")
            if abs(a[1] - b[1]) > max(8, abs(a[0] - b[0]) * 0.20):
                return unavailable("Shoulder or hip points are tilted. Review the points or use a level, upright photo.")
    values = [guides.get(key) for key in OUTLINE_LEVELS]
    if any(not isinstance(y, (int, np.integer)) or not 2 <= y < size[1] - 2 for y in values):
        return unavailable("Place all five guides inside the photo.")
    if not all(b - a >= 5 for a, b in zip(values, values[1:])):
        return unavailable("Guide order must be neck, chest, waist, abdomen, then hips, at least 5 pixels apart.")
    if values[0] >= shoulder[1]:
        return unavailable("Put the neck guide above the shoulder points.")
    mouth = (head or {}).get("mouth_y")
    if mouth is not None and values[0] <= mouth:
        return unavailable("Put the neck guide below the mouth.")
    if values[1] < shoulder[1] or values[-1] > hip[1] + torso_height * 0.18:
        return unavailable("Keep chest-to-hip guides on the torso; review the shoulder and hip points.")

    missing_arms = [f"{side}_{part}" for side in ("left", "right") for part in ("elbow", "wrist")
                    if f"{side}_{part}" not in points]
    if missing_arms and view == "front":
        result["notes"].append("Some arm points need review; arm overlap cannot be fully checked. Keep arms away from the torso.")
    shoulder_span = measurements["lengths"].get("shoulder_joint_span_px")
    for key, y in guides.items():
        center_x = shoulder[0] + (hip[0] - shoulder[0]) * (y - shoulder[1]) / torso_height
        edges, status = mask_span(mask, int(y), center_x)
        if edges is not None and key != "neck" and arm_overlaps_guide(points, y, *edges, view=view):
            edges, status = None, "An arm overlaps this guide. Hold arms clear of the torso and rescan."
        if edges is not None and key == "neck" and view == "front" and shoulder_span and edges[1] - edges[0] > 0.6 * shoulder_span:
            edges, status = None, "The neck outline is wider than expected; hair or a collar may cover it. Use a tape measurement instead."
        if edges is not None:
            result["sections"][key] = {"span_px": edges[1] - edges[0], "edges": edges, "status": status}
        else:
            result["sections"][key]["status"] = status
    for name, (top, bottom) in {
        "waist_chest": ("waist", "chest"), "waist_hips": ("waist", "hips"),
        "chest_hips": ("chest", "hips"), "abdomen_waist": ("abdomen", "waist"),
    }.items():
        a, b = result["sections"][top]["span_px"], result["sections"][bottom]["span_px"]
        if a is not None and b is not None:
            result["ratios"][name] = a / b
    available = sum(section["span_px"] is not None for section in result["sections"].values())
    result["status"] = ("Outline estimates — review marked levels" if available == len(OUTLINE_LEVELS)
                        else "Partial outline — review unavailable levels" if available else "Needs review")
    result["notes"].extend([
        "The outline follows clothing, hair and other visible contours. Loose clothing hides the body outline.",
        "These are 2D widths or depths at the marked levels, not circumferences.",
    ])
    return result


def visible_feature_list(profile: dict, measurements: dict, scale: dict) -> list[dict]:
    """One shared description list for the text download and the CSV."""
    axis = profile["axis"]
    features = []
    for key, label in OUTLINE_LEVELS.items():
        section = profile["sections"][key]
        value = section["span_px"]
        detail = (f"Visible {axis}: {format_length(value, scale)} ({value:.1f} px)."
                  if value is not None and scale["unit"] != "px" else
                  f"Visible {axis}: {value:.1f} px." if value is not None else section["status"])
        features.append({"Feature": f"{label} outline", "Description": detail,
                         "Status": "Estimate; check guide" if value is not None else "Unavailable"})
    for key, label, first, second in (
        ("waist_chest", "Waist / chest outline", "Waist", "chest"),
        ("waist_hips", "Waist / hip outline", "Waist", "hip"),
        ("chest_hips", "Chest / hip balance", "Chest", "hip"),
        ("abdomen_waist", "Abdomen / waist outline", "Abdomen", "waist"),
    ):
        value = profile["ratios"][key]
        if value is None:
            description = "Needs clear outlines at both marked levels."
        else:
            if round(value, 2) == 1:
                relationship = f"about the same {axis} as"
            elif axis == "width":
                relationship = "narrower than" if value < 1 else "wider than"
            else:
                relationship = "shallower than" if value < 1 else "deeper than"
            description = f"{first} outline is {relationship} the {second} outline ({value:.2f}× at the marked guides)."
        features.append({"Feature": label, "Description": description,
                         "Status": "Projected estimate" if value is not None else "Unavailable"})
    if profile["view"] == "front":
        for key, label, explanation in (
            ("shoulder_hip_joint_ratio", "Shoulder / hip joint balance", "Shoulder-joint span is {value:.2f}× the hip-joint span; this is not outer body width."),
            ("torso_leg_ratio", "Torso / leg proportions", "Torso length is {value:.2f}× the average hip–knee–ankle path."),
            ("arm_torso_ratio", "Arm / torso proportions", "Average shoulder–elbow–wrist path is {value:.2f}× the torso length."),
        ):
            value = measurements["ratios"][key]
            features.append({"Feature": label, "Description": explanation.format(value=value) if value is not None
                             else measurements["statuses"][key],
                             "Status": "Projected estimate" if value is not None else "Unavailable"})
    return features


def draw_feature_diagram(image, mask, profile: dict, scale: dict):
    """Keep guide labels outside the photo so the contours stay visible."""
    header, panel, footer = 66, 430, 84
    height = max(image.height, 640)
    canvas = Image.new("RGB", (image.width + panel, height + header + footer), "#F4F7FA")
    picture = image.copy()
    if mask is not None and np.shape(mask) == (image.height, image.width):
        binary = np.asarray(mask) >= 0.5
        inner = np.zeros_like(binary)
        inner[1:-1, 1:-1] = (binary[1:-1, 1:-1] & binary[:-2, 1:-1] & binary[2:, 1:-1]
                             & binary[1:-1, :-2] & binary[1:-1, 2:])
        edge = Image.fromarray(((binary & ~inner) * 220).astype("uint8"))
        picture = Image.composite(Image.new("RGB", image.size, "#32C6D4"), picture, edge)
    canvas.paste(picture, (0, header))
    draw = ImageDraw.Draw(canvas)
    draw.text((18, 16), f"Visible outline — {profile['view']} {profile['axis']}s", font=font(24, True), fill="#172B4D")
    x = image.width + 18
    draw.text((x, header + 10), "Marked outline levels", font=font(21, True), fill="#172B4D")
    for index, (key, label) in enumerate(OUTLINE_LEVELS.items(), 1):
        y, section, color = profile["guides"][key], profile["sections"][key], OUTLINE_COLORS[key]
        guide_y = header + int(np.clip(y, 0, image.height - 1))
        draw.line((0, guide_y, image.width - 1, guide_y), fill=color, width=1)
        if section["edges"] is not None:
            left, right = section["edges"]
            draw.line((left, guide_y, right, guide_y), fill=color, width=4)
            for px in (left, right):
                draw.ellipse((px - 4, guide_y - 4, px + 4, guide_y + 4), fill=color, outline="white", width=1)
        draw.rectangle((4, guide_y - 10, 24, guide_y + 10), fill=color)
        draw.text((8, guide_y - 9), str(index), font=font(14, True), fill="white")
        top = header + 50 + (index - 1) * 100
        draw.text((x, top), f"{index}. {label}", font=font(20, True), fill=color)
        value = section["span_px"]
        text = format_length(value, scale) if value is not None else "Needs review"
        draw.text((x, top + 27), text, font=font(19), fill="#172B4D")
        if value is not None and scale["unit"] != "px":
            detail = f"{value:.1f} px; {profile['axis']} at this guide"
        else:
            detail = f"{profile['axis'].capitalize()} at Y={y} px" if value is not None else section["status"]
        draw.multiline_text((x, top + 53), "\n".join(textwrap.wrap(detail, 43)[:2]), font=font(14), fill="#3B4A60", spacing=3)
    draw.text((x, header + 560), "Check the guide locations on the photo.", font=font(16, True), fill="#172B4D")
    draw.multiline_text((18, height + header + 14),
                        "Visible clothing outline only. Width/depth is not circumference.\nArms, loose clothes, and camera angle can change these estimates.",
                        font=font(17), fill="#3B4A60", spacing=5)
    return canvas


def ratios_csv(measurements: dict, size: tuple[int, int], threshold: float, rows: list[dict],
               scale: dict | None = None, profile: dict | None = None) -> bytes:
    """Export blank numeric cells for unavailable values; never export fake zeros."""
    scale = scale or make_length_scale(measurements)
    record = {
        "measurement_method": "2d_projected_pose_landmarks",
        "image_width_px": size[0], "image_height_px": size[1],
        "minimum_landmark_score": threshold,
        "any_manually_checked_points": any(row.get("manually_checked", False) for row in rows),
        **measurements["ratios"], **measurements["lengths"],
        **{name + "_status": status for name, status in measurements["statuses"].items()},
        "length_display_unit": scale["unit"], "length_scale_method": scale["method"],
        "length_scale_status": scale["status"], "display_units_per_pixel": scale["factor"],
        "provided_standing_height": scale["known_height"],
        "height_head_y_px": scale["head_y"], "height_soles_y_px": scale["sole_y"],
        "height_guides_confirmed": scale["confirmed"],
    }
    for key, value in measurements["lengths"].items():
        if scale["unit"] != "px":
            record[key.removesuffix("_px") + "_" + scale["unit"]] = converted_length(value, scale)
        record[key.removesuffix("_px") + "_status"] = measurements["length_statuses"][key]
    if profile is not None:
        record.update({"outline_method": "clothed_person_mask_connected_row_span",
                       "outline_view": profile["view"], "outline_axis": profile["axis"],
                       "outline_status": profile["status"], "outline_mask_cutoff": 0.5,
                       "outline_notes": " | ".join(profile["notes"])})
        for key, section in profile["sections"].items():
            record[f"outline_{key}_span_px"] = section["span_px"]
            record[f"outline_{key}_guide_y_px"] = profile["guides"][key]
            record[f"outline_{key}_status"] = section["status"]
            if scale["unit"] != "px":
                record[f"outline_{key}_span_{scale['unit']}"] = converted_length(section["span_px"], scale)
        record.update({f"outline_{key}_ratio": value for key, value in profile["ratios"].items()})
        record["physical_feature_list"] = " | ".join(f"{row['Feature']}: {row['Description']}" for row in visible_feature_list(profile, measurements, scale))
    output = io.StringIO(newline="")
    writer = csv.DictWriter(output, fieldnames=list(record))
    writer.writeheader()
    writer.writerow({key: ("" if value is None else round(value, 6) if isinstance(value, float) else value)
                     for key, value in record.items()})
    return output.getvalue().encode("utf-8")


# ---------------------------------------------------------------------------
# Scan sessions: images stay in memory, never on disk
# ---------------------------------------------------------------------------

class ScanStore:
    """A small in-memory cache of recent scans so guides can be adjusted."""

    def __init__(self, limit=6):
        self._items = OrderedDict()
        self._lock = threading.Lock()
        self._limit = limit

    def add(self, scan: dict) -> str:
        scan_id = secrets.token_urlsafe(12)
        with self._lock:
            self._items[scan_id] = scan
            while len(self._items) > self._limit:
                self._items.popitem(last=False)
        return scan_id

    def get(self, scan_id) -> dict:
        with self._lock:
            if not isinstance(scan_id, str) or scan_id not in self._items:
                raise SurveyError("This scan is no longer in memory (the app may have restarted). Please scan again.")
            self._items.move_to_end(scan_id)
            return self._items[scan_id]

    def forget(self, scan_id):
        with self._lock:
            self._items.pop(scan_id, None)

    def clear(self):
        with self._lock:
            self._items.clear()


SCANS = ScanStore()


def _data_url(image, fmt="JPEG", **options) -> str:
    buffer = io.BytesIO()
    image.save(buffer, format=fmt, **options)
    mime = "image/jpeg" if fmt == "JPEG" else "image/png"
    return f"data:{mime};base64," + base64.b64encode(buffer.getvalue()).decode("ascii")


def mask_overlay(mask, size):
    """A transparent PNG with the person outline, for drawing over the photo."""
    if mask is None or np.shape(mask) != (size[1], size[0]):
        return None
    binary = np.asarray(mask) >= 0.5
    inner = np.zeros_like(binary)
    inner[1:-1, 1:-1] = (binary[1:-1, 1:-1] & binary[:-2, 1:-1] & binary[2:, 1:-1]
                         & binary[1:-1, :-2] & binary[1:-1, 2:])
    edge = binary & ~inner
    thick = edge.copy()
    thick[1:] |= edge[:-1]
    thick[:-1] |= edge[1:]
    thick[:, 1:] |= edge[:, :-1]
    thick[:, :-1] |= edge[:, 1:]
    rgba = np.zeros((size[1], size[0], 4), dtype=np.uint8)
    rgba[binary] = (50, 198, 212, 38)
    rgba[thick] = (50, 198, 212, 255)
    return _data_url(Image.fromarray(rgba, "RGBA"), "PNG", optimize=True)


def analyze_upload(raw: bytes, view: str, source: str) -> dict:
    view = _choice(view, "scan view", SCAN_VIEWS)
    source = _choice(source, "scan source", SCAN_SOURCES)
    image = load_photo(raw)
    detection = ENGINE.detect_photo(image)
    measurements = calculate_ratios(detection["rows"], image.size, 0.6)
    defaults = {"guides": default_guides(measurements, detection["head"], image.size, view),
                **default_height_guides(detection["mask"], detection["rows"], image.size)}
    scan = {"image": image, "mask": detection["mask"], "rows": detection["rows"], "head": detection["head"],
            "view": view, "source": source, "defaults": defaults,
            "created": datetime.now(timezone.utc).replace(microsecond=0).isoformat()}
    scan_id = SCANS.add(scan)
    return {"scan_id": scan_id, "view": view, "source": source, "width": image.width, "height": image.height,
            "image": _data_url(image, "JPEG", quality=90), "mask": mask_overlay(detection["mask"], image.size),
            "rows": detection["rows"], "head": detection["head"], "defaults": defaults}


def scan_settings(payload, scan: dict) -> dict:
    """Validate the editable review settings sent by the browser."""
    if not isinstance(payload, dict):
        raise SurveyError("Scan settings must be a JSON object.")
    allowed = {"scan_id", "rows", "threshold", "guides", "head_y", "sole_y", "height_cm", "height_confirmed", "unit", "kind"}
    if set(payload) - allowed:
        raise SurveyError("The scan settings contain unrecognized fields.")
    width, height = scan["image"].size
    rows = copy.deepcopy(scan["rows"])
    if payload.get("rows") is not None:
        edits = payload["rows"]
        if not isinstance(edits, list) or len(edits) != len(rows):
            raise SurveyError("Send all twelve body points.")
        by_name = {row["landmark"]: row for row in rows}
        seen = set()
        for item in edits:
            if not isinstance(item, dict) or item.get("landmark") not in by_name or item["landmark"] in seen:
                raise SurveyError("Body points must use the listed landmark names once each.")
            seen.add(item["landmark"])
            row = by_name[item["landmark"]]
            row["x_px"] = _number(item.get("x_px"), "Point X (px)", 0, width - 1)
            row["y_px"] = _number(item.get("y_px"), "Point Y (px)", 0, height - 1)
            checked = item.get("manually_checked", False)
            if not isinstance(checked, bool):
                raise SurveyError("Manually checked must be true or false.")
            row["manually_checked"] = checked
    guides = payload.get("guides") or scan["defaults"]["guides"]
    if not isinstance(guides, dict) or set(guides) != set(OUTLINE_LEVELS):
        raise SurveyError("Send all five outline guides.")
    confirmed = payload.get("height_confirmed", False)
    if not isinstance(confirmed, bool):
        raise SurveyError("Height confirmation must be true or false.")
    return {
        "rows": rows,
        "threshold": _number(payload.get("threshold", 0.6), "Minimum landmark score", 0.2, 0.95),
        "guides": {key: _number(guides[key], f"{OUTLINE_LEVELS[key]} guide", 0, height - 1, True) for key in OUTLINE_LEVELS},
        "head_y": _number(payload.get("head_y", scan["defaults"]["head_y"]), "Head-top guide", 0, height - 1, True),
        "sole_y": _number(payload.get("sole_y", scan["defaults"]["sole_y"]), "Soles guide", 0, height - 1, True),
        "height_cm": _optional_number(payload.get("height_cm"), "Height (cm)", 50, 250),
        "confirmed": confirmed,
        "unit": _choice(payload.get("unit", "cm"), "length unit", ["cm", "in"]),
    }


def _round(value, digits=2):
    if value is None:
        return None
    value = float(value)
    return round(value, digits) if math.isfinite(value) else None


def _bounded(value, low, high, digits=2):
    value = _round(value, digits)
    return value if value is not None and low <= value <= high else None


def _evaluate(scan: dict, settings: dict):
    size = scan["image"].size
    measurements = calculate_ratios(settings["rows"], size, settings["threshold"])
    height_cm = settings["height_cm"]
    unit = settings["unit"]
    known = None if height_cm is None else (height_cm if unit == "cm" else height_cm / 2.54)
    display = make_length_scale(measurements, unit, known_height=known, head_y=settings["head_y"],
                                sole_y=settings["sole_y"], confirmed=settings["confirmed"], image_height=size[1])
    cm_per_px = None if display["factor"] is None else display["factor"] * (1 if unit == "cm" else 2.54)
    outline = analyze_outline(scan["mask"], measurements, scan["head"], size, settings["guides"], scan["view"])
    return measurements, display, cm_per_px, outline


def measure_scan(scan: dict, settings: dict) -> dict:
    """Ratios, lengths and outline spans for one scan with the user's review settings."""
    measurements, display, cm_per_px, outline = _evaluate(scan, settings)
    to_cm = lambda px: None if px is None or cm_per_px is None else px * cm_per_px
    lengths = {key.removesuffix("_px"): {"label": LENGTH_LABELS[key], "px": _round(value), "cm": _round(to_cm(value)),
                                         "status": measurements["length_statuses"][key]}
               for key, value in measurements["lengths"].items()}
    sections = {}
    for key, section in outline["sections"].items():
        sections[key] = {"guide_y": outline["guides"][key], "status": section["status"],
                         "edges": None if section["edges"] is None else [_round(v, 1) for v in section["edges"]],
                         "span_px": _round(section["span_px"], 1), "span_cm": _round(to_cm(section["span_px"]))}
    calibrated = cm_per_px is not None
    summary = {"source": scan["source"], "calibrated": calibrated, "scanned_at": scan["created"]}
    if scan["view"] == "front":
        summary["ratios"] = {key: _bounded(value, 0.05, 10, 4) for key, value in measurements["ratios"].items()}
        summary["lengths_cm"] = {key: _bounded(to_cm(measurements["lengths"][key + "_px"]), 0.5, 300) for key in BODY_LENGTH_KEYS}
        summary["widths_cm"] = {key: _bounded(sections[key]["span_cm"], 1, 200) for key in OUTLINE_LEVELS}
    else:
        summary["depths_cm"] = {key: _bounded(sections[key]["span_cm"], 1, 200) for key in OUTLINE_LEVELS}
    return {
        "view": scan["view"], "width": scan["image"].width, "height": scan["image"].height,
        "points_ok": sorted(measurements["points"]), "problems": measurements["problems"],
        "ratios": {key: _round(value, 4) for key, value in measurements["ratios"].items()},
        "ratio_statuses": measurements["statuses"], "lengths": lengths,
        "scale": {"cm_per_px": _round(cm_per_px, 6), "status": display["status"]},
        "outline": {"status": outline["status"], "notes": outline["notes"], "axis": outline["axis"],
                    "sections": sections,
                    "ratios": {key: _round(value, 4) for key, value in outline["ratios"].items()}},
        "summary": summary,
    }


def export_scan(scan: dict, settings: dict, kind: str):
    """Downloadable PNG diagrams and the detailed per-scan CSV."""
    measurements, display, _, outline = _evaluate(scan, settings)
    if kind == "ratios_png":
        output = io.BytesIO()
        draw_diagram(scan["image"], settings["rows"], measurements, display).save(output, format="PNG")
        return output.getvalue(), "image/png"
    if kind == "outline_png":
        output = io.BytesIO()
        draw_feature_diagram(scan["image"], scan["mask"], outline, display).save(output, format="PNG")
        return output.getvalue(), "image/png"
    if kind == "scan_csv":
        return ratios_csv(measurements, scan["image"].size, settings["threshold"], settings["rows"], display, outline), "text/csv; charset=utf-8"
    raise SurveyError("Choose a valid download.")


def analyze_live_frame(raw: bytes, threshold: float) -> dict:
    """Landmarks and ratios for one live camera frame (pixels only; no outline)."""
    if not raw or len(raw) > MAX_LIVE_BYTES:
        raise ValueError("Camera frames must be smaller than 2 MB.")
    try:
        with Image.open(io.BytesIO(raw)) as source:
            image = source.convert("RGB")
    except (UnidentifiedImageError, OSError) as error:
        raise ValueError("The camera frame could not be read.") from error
    image.thumbnail((LIVE_IMAGE_EDGE, LIVE_IMAGE_EDGE))
    result = ENGINE.detect_live(image)
    ratios = dict.fromkeys(RATIO_LABELS)
    if result["rows"]:
        ratios = {key: _round(value, 4) for key, value in calculate_ratios(result["rows"], image.size, threshold)["ratios"].items()}
    return {"width": image.width, "height": image.height, "rows": result["rows"],
            "message": result["message"], "ratios": ratios}


APP_HTML = r'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Style Compass · Outfit preference survey</title>
<meta name="description" content="Build a personal outfit preference profile for occasion, weather, color, proportion and comfort, with an optional body proportion scan.">
<style>
:root{color-scheme:light;--ink:#19233c;--muted:#647086;--blue:#3946a3;--blue-dark:#29377e;--line:#e2e7ef;--soft:#f5f7fb;--accent:#c86c4c;--green:#227a69;--radius:20px}
*{box-sizing:border-box}body{margin:0;background:#f5f7fb;color:var(--ink);font-family:Inter,ui-sans-serif,system-ui,-apple-system,"Segoe UI",sans-serif;font-size:16px;line-height:1.5}button,input,select{font:inherit}button{cursor:pointer}button:disabled{cursor:not-allowed;opacity:.55}button,input,select,summary{outline-offset:4px}button:focus-visible,input:focus-visible,select:focus-visible,summary:focus-visible{outline:3px solid #7284e6}a{color:var(--blue)}[hidden]{display:none!important}.shell{max-width:1220px;margin:auto;padding:0 36px}header{height:94px;display:flex;align-items:center;justify-content:space-between;border-bottom:1px solid var(--line);gap:16px}.brand{display:flex;align-items:center;gap:12px;font-size:17px;font-weight:800;letter-spacing:.07em}.mark{display:grid;grid-template-columns:repeat(2,8px);gap:4px;background:var(--blue);border-radius:11px;padding:12px}.mark i{height:8px;width:8px;border-radius:2px;background:white}.mark i:last-child{background:#f0ad8f}.header-actions{display:flex;gap:4px}.quiet{border:0;background:transparent;color:var(--muted);padding:10px 12px;border-radius:9px;min-height:44px;font-size:14px}.quiet:hover{background:#e9edf6;color:var(--ink)}.hero{padding:43px 0 29px}.eyebrow{text-transform:uppercase;letter-spacing:.12em;font-size:12px;font-weight:800;color:var(--blue);margin-bottom:9px}h1{font-size:clamp(30px,4vw,45px);line-height:1.14;letter-spacing:-.045em;margin:0 0 14px;font-weight:750}h2{font-size:24px;letter-spacing:-.025em;margin:0 0 8px}h3{font-size:18px;letter-spacing:-.015em;margin:0}h4{font-size:15px;margin:0 0 4px}p{margin:0}.intro{max-width:690px;color:var(--muted);font-size:17px}.layout{display:grid;grid-template-columns:minmax(0,1fr) 306px;gap:28px;align-items:start;padding-bottom:45px}.steps{display:grid;grid-template-columns:repeat(4,1fr);gap:7px;margin-bottom:22px}.step{background:transparent;text-align:left;border:0;border-bottom:3px solid #dbe0ea;color:var(--muted);padding:13px 8px 14px;min-height:54px;font-size:14px;font-weight:650}.step.active{color:var(--blue);border-color:var(--blue)}.step.done{border-color:#9ca8cf;color:#485779}.page-title{margin-bottom:18px}.page-title p{color:var(--muted);font-size:14px}.card{border:1px solid var(--line);border-radius:var(--radius);padding:24px;background:white;margin-bottom:16px;box-shadow:0 4px 14px #20345a03}.card-head{display:flex;align-items:start;justify-content:space-between;gap:16px;margin-bottom:18px}.helper{font-size:14px;color:var(--muted);margin-top:4px;max-width:530px}.flex{font-size:12px;color:var(--muted);display:flex;align-items:center;gap:5px;white-space:nowrap;padding-top:3px}.flex input{accent-color:var(--blue);width:15px;height:15px}.group-body.disabled{opacity:.42}.field{display:flex;flex-direction:column;gap:7px;margin-bottom:16px}.field:last-child{margin-bottom:0}label.field-label{font-weight:650;font-size:14px}.grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:16px}.grid.three{grid-template-columns:repeat(3,minmax(0,1fr))}.grid.five{grid-template-columns:repeat(5,minmax(0,1fr));gap:10px;margin-top:12px}select,input[type=number],input[type=text]{min-height:46px;width:100%;border:1px solid #cfd7e5;border-radius:10px;background:white;padding:10px 12px;color:var(--ink)}select{appearance:none;padding-right:38px;background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='18' height='18' viewBox='0 0 24 24'%3E%3Cpath d='m7 10 5 5 5-5' fill='none' stroke='%23647086' stroke-width='1.8'/%3E%3C/svg%3E");background-repeat:no-repeat;background-position:right 12px center}input[type=number]::placeholder,input[type=text]::placeholder{color:#8b95a6}.invalid{border-color:#d0573a!important;background:#fff6f3!important}.chips{display:flex;flex-wrap:wrap;gap:8px}.chip{background:white;border:1px solid #d9dfeb;border-radius:10px;color:#556079;padding:9px 13px;font-size:14px;min-height:42px;transition:background .15s,border-color .15s}.chip:hover{border-color:#a7b0d0}.chip[aria-pressed=true]{background:#edf0ff;border-color:#9da8df;color:var(--blue);box-shadow:inset 0 0 0 1px #9da8df}.range-head{display:flex;justify-content:space-between;align-items:center;gap:16px;margin-bottom:9px;font-size:14px;font-weight:650}.range-head output{background:#edf0ff;color:var(--blue);padding:3px 10px;border-radius:7px;white-space:nowrap;font-variant-numeric:tabular-nums}input[type=range]{width:100%;height:22px;accent-color:var(--blue);cursor:pointer;margin:0}.range-labels{display:flex;justify-content:space-between;font-size:12px;color:var(--muted);margin-top:6px;gap:12px}.range-field+.range-field{margin-top:23px}.note{font-size:12px;color:var(--muted);margin-top:12px}.palette{display:flex;flex-wrap:wrap;gap:12px;margin:13px 0 20px}.color-slot{display:flex;flex-direction:column;align-items:center;gap:6px;position:relative}.color-slot input[type=color]{border:1px solid #d9dfeb;width:65px;height:55px;background:white;border-radius:11px;padding:3px;cursor:pointer}.color-slot input[type=color]::-webkit-color-swatch-wrapper{padding:0}.color-slot input[type=color]::-webkit-color-swatch{border:0;border-radius:7px}.color-slot code{font-size:11px;color:var(--muted)}.remove-color{position:absolute;right:-6px;top:-7px;border:1px solid var(--line);background:white;border-radius:50%;height:24px;width:24px;font-size:16px;line-height:18px;color:var(--muted);padding:0}.add-color{min-height:55px;align-self:start;border:1px dashed #bdc7dd;border-radius:11px;background:#f8f9fe;color:var(--blue);padding:0 15px;font-size:14px}.button{border:0;min-height:48px;border-radius:11px;padding:12px 19px;font-weight:650;font-size:14px;background:var(--blue);color:white;display:inline-flex;justify-content:center;align-items:center;text-decoration:none}.button:hover{background:var(--blue-dark)}.button.secondary{border:1px solid #cfd7e5;background:white;color:var(--ink)}.button.secondary:hover{background:#f0f3fa}.footer-nav{display:flex;align-items:center;justify-content:space-between;gap:14px;padding:6px 0 16px}.footer-nav .step-count{font-size:12px;color:var(--muted)}.sidebar{position:sticky;top:25px;margin-top:0}.direction{background:#202c51;color:white;border:0;padding:25px;border-radius:var(--radius);overflow:hidden}.direction .eyebrow{color:#b6c2f2;font-size:11px}.direction h2{font-size:22px;line-height:1.25;margin:9px 0 12px}.direction p{font-size:14px;color:#bac5df}.sketch{height:230px;display:flex;align-items:center;justify-content:center;margin:20px 0;background:linear-gradient(145deg,#2b3962,#263258);border-radius:13px;position:relative}.sketch-body{display:flex;flex-direction:column;align-items:center;filter:drop-shadow(0 5px 5px #0002)}.sketch-top{width:114px;clip-path:polygon(25% 0,40% 0,43% 10%,57% 10%,60% 0,75% 0,100% 30%,80% 47%,73% 36%,73% 100%,27% 100%,27% 36%,20% 47%,0 30%);border-radius:3px}.sketch-bottom{width:80px;clip-path:polygon(0 0,100% 0,93% 100%,56% 100%,50% 31%,44% 100%,7% 100%);margin-top:3px}.sketch-label{position:absolute;right:13px;bottom:11px;color:#cbd4ea;font-size:11px}.mini-palette{display:flex;gap:8px;margin-bottom:20px}.mini-swatch{width:30px;height:30px;border:1px solid #ffffff50;border-radius:50%}.direction dl{margin:0}.direction dl div{display:flex;justify-content:space-between;gap:16px;border-top:1px solid #ffffff19;padding:11px 0;font-size:12px}.direction dt{color:#bac5df}.direction dd{margin:0;text-align:right;max-width:160px}.side-note{font-size:12px;color:var(--muted);padding:15px 6px}.side-note strong{color:#4b5771;font-weight:650}details{margin-top:10px}details summary{cursor:pointer;font-size:14px;color:var(--blue);font-weight:650;padding:7px 0}details .grid{margin-top:13px}.status{padding:13px 17px;border-radius:11px;margin-bottom:18px;font-size:14px;border:1px solid #b5d5cc;background:#edf8f3;color:#266652}.status.error{background:#fff2ed;border-color:#efc1ad;color:#923a1e}.status code{display:block;margin-top:8px;font-size:12px;background:#ffffffb0;padding:8px 10px;border-radius:8px;user-select:all;white-space:pre-wrap;word-break:break-all}.result-hero{padding:30px;background:linear-gradient(120deg,#e9edff,#f7f9ff);border:1px solid #dbe1fb;border-radius:var(--radius);margin-bottom:22px}.result-hero .eyebrow{color:var(--green)}.result-hero p{color:var(--muted);font-size:15px;margin-top:9px}.result-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:13px}.result-card{padding:20px;border:1px solid var(--line);border-radius:15px;background:white}.result-card .name{font-size:12px;color:var(--muted);margin-bottom:7px}.result-card .value{font-size:17px;font-weight:700;line-height:1.4}.result-card .detail{font-size:12px;color:var(--muted);margin-top:8px}.result-card.inactive{background:#f6f7fa}.downloads{display:flex;flex-wrap:wrap;gap:10px;margin-top:23px}.wide{grid-column:1/-1}.matrix-scroll,.table-scroll{overflow:auto;max-height:320px;margin:12px 0;border:1px solid var(--line);border-radius:10px}table{width:100%;border-collapse:collapse;font-size:12px;background:white}th,td{padding:9px 11px;border-bottom:1px solid var(--line);text-align:left;white-space:nowrap}td.wrap{white-space:normal;min-width:220px}th{background:#f2f4fa;position:sticky;top:0;z-index:1}td.value{text-align:right;font-variant-numeric:tabular-nums}table.compact td{padding:5px 8px}table.compact input[type=number]{min-height:34px;width:92px;padding:4px 8px}.matrix-note{font-size:13px;color:var(--muted)}.rubric{font-size:13px;color:var(--muted);padding:17px 3px 0}.app-footer{border-top:1px solid var(--line);padding:23px 0 30px;color:var(--muted);font-size:12px;display:flex;justify-content:space-between;gap:15px}
.seg{display:inline-flex;flex-wrap:wrap;background:#eef1f7;border-radius:11px;padding:4px;gap:4px}.seg button{border:0;background:transparent;border-radius:8px;padding:7px 13px;min-height:36px;font-size:13px;color:var(--muted);font-weight:650}.seg button[aria-pressed=true]{background:white;color:var(--blue);box-shadow:0 1px 3px #20345a26}.scan-slots{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-bottom:16px}.slot{border:1px solid var(--line);border-radius:13px;padding:12px 14px;text-align:left;background:white;min-height:64px}.slot[aria-pressed=true]{border-color:#9da8df;background:#edf0ff;box-shadow:inset 0 0 0 1px #9da8df}.slot .t{font-weight:700;font-size:14px;color:var(--ink)}.slot .d{font-size:12px;color:var(--muted);margin-top:2px}.scan-toolbar{display:flex;flex-wrap:wrap;gap:10px 16px;align-items:center;margin-bottom:14px}.scan-toolbar .note{margin:0;flex:1;min-width:220px}.dropzone{border:2px dashed #bdc7dd;border-radius:14px;background:#f8f9fe;padding:30px 20px;text-align:center;color:var(--muted);font-size:14px;display:flex;flex-direction:column;align-items:center;gap:10px}.dropzone.drag{border-color:var(--blue);background:#edf0ff}.stage{position:relative;background:#0e1424;border-radius:14px;overflow:hidden;line-height:0}.stage canvas,.stage video{display:block;width:100%;height:auto;max-height:72vh;object-fit:contain}#scan-canvas{max-height:none}.mirror{position:relative;transform:scaleX(-1)}.mirror .overlay{position:absolute;inset:0;width:100%;height:100%;max-height:none}.stage-msg{position:absolute;left:12px;top:12px;right:12px;background:#172a3ad9;color:white;padding:8px 12px;border-radius:9px;font-size:13px;line-height:1.4}.countdown{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;font-size:110px;font-weight:800;color:white;text-shadow:0 4px 24px #000c;line-height:1}.camera-empty{min-height:260px;display:flex;align-items:center;justify-content:center;color:#cbd4ea;font-size:14px;line-height:1.5;padding:20px;text-align:center}.controls{display:flex;flex-wrap:wrap;gap:10px;align-items:center;margin:14px 0}.controls label{font-size:13px;color:var(--muted);display:flex;align-items:center;gap:8px}.controls select{min-height:40px;width:auto;padding:6px 34px 6px 10px}.metrics{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px;margin-top:14px}.metric{background:var(--soft);border-radius:12px;padding:12px 14px}.metric .k{font-size:12px;color:var(--muted)}.metric .v{font-size:22px;font-weight:750;font-variant-numeric:tabular-nums;line-height:1.3}.metric .s{font-size:11px;color:var(--muted)}.guide-row{display:grid;grid-template-columns:110px minmax(0,1fr) 54px;gap:10px;align-items:center;font-size:13px;margin:8px 0}.guide-row output{font-size:12px;color:var(--muted);text-align:right;font-variant-numeric:tabular-nums}.sw{display:inline-block;width:10px;height:10px;border-radius:3px;margin-right:6px}.check{display:flex;gap:8px;align-items:center;font-size:13px;font-weight:600;margin-top:10px}.check input{width:17px;height:17px;accent-color:var(--blue)}.fat-hero{display:flex;gap:18px;align-items:center;flex-wrap:wrap;background:var(--soft);border-radius:14px;padding:16px 18px;margin-bottom:6px}.fat-hero .big{font-size:40px;font-weight:800;letter-spacing:-.03em;line-height:1}.fat-hero .k{font-weight:700}.fat-hero .note{margin-top:2px}.pill{display:inline-block;font-size:11px;font-weight:700;padding:2px 8px;border-radius:999px;background:#edf0ff;color:var(--blue)}.pill.ok{background:#edf8f3;color:#266652}ul.notes{margin:12px 0 0;padding-left:18px;font-size:12px;color:var(--muted)}ul.notes li+li{margin-top:4px}
@media(max-width:980px){.shell{padding:0 22px}.layout{grid-template-columns:minmax(0,1fr) 260px;gap:20px}.direction{padding:20px}.card{padding:20px}.grid.five{grid-template-columns:repeat(3,minmax(0,1fr))}}
@media(max-width:760px){header{height:80px}.brand{font-size:14px;gap:8px}.header-actions{gap:0}.quiet{font-size:12px;padding:8px}.hero{padding:30px 0 22px}.intro{font-size:15px}.layout{display:block}.sidebar{position:static;margin-top:12px}.direction{display:none}.side-note{padding:10px 0}.grid,.grid.three{grid-template-columns:1fr;gap:8px}.grid.five{grid-template-columns:repeat(2,minmax(0,1fr))}.card-head{gap:10px;flex-wrap:wrap}.card{padding:19px}.flex{font-size:11px}.result-grid,.metrics,.scan-slots{grid-template-columns:1fr}.app-footer{flex-direction:column;gap:4px}.step{font-size:12px;padding:11px 4px}.result-hero{padding:22px}.range-labels{font-size:11px}.shell{padding:0 18px}}
</style></head>
<body><div class="shell">
<header><div class="brand"><span class="mark" aria-hidden="true"><i></i><i></i><i></i><i></i></span>STYLE COMPASS</div><div class="header-actions"><a class="button secondary" href="/">MATLAB outfit studio</a><button class="quiet" id="import-button" type="button">Import profile</button><button class="quiet" id="reset-button" type="button">Start over</button><input type="file" id="import-file" accept=".json,application/json" hidden></div></header>
<section class="hero"><div class="eyebrow">Your style, in a few choices</div><h1>Find your kind of outfit.</h1><p class="intro">Tell us where you’re going and what feels like you, then add an optional body proportion scan. Build a personal style profile for your next outfit.</p></section>
<div id="status" class="status" role="status" aria-live="polite" hidden></div>
<div class="layout"><main>
<div id="survey-view"><nav class="steps" aria-label="Survey sections"><button type="button" class="step active" data-step="0">The occasion</button><button type="button" class="step" data-step="1">The look</button><button type="button" class="step" data-step="2">Body scan</button><button type="button" class="step" data-step="3">Fit &amp; comfort</button></nav>
<form id="survey-form" novalidate>
<section class="survey-page" data-page="0"><div class="page-title"><h2 tabindex="-1">Start with the plan.</h2><p>Choose your occasion, conditions and favorite era influences.</p></div>
<article class="card"><div class="card-head"><div><h3>What are you dressing for?</h3><p class="helper">The occasion gives your outfit a starting point.</p></div></div><div class="field"><label class="field-label" for="occasion">Occasion</label><select id="occasion" data-key="occasion"></select></div></article>
<article class="card" data-group="weather"><div class="card-head"><div><h3>Weather &amp; warmth</h3><p class="helper">What conditions should your outfit feel comfortable in?</p></div><label class="flex"><input type="checkbox" data-flex="weather">Open to any</label></div><div class="group-body"><div class="grid"><div class="field"><label class="field-label" for="weather">Expected weather</label><select id="weather" data-key="weather"></select></div><div class="field"><label class="field-label" for="season">Season</label><select id="season" data-key="season"></select></div></div><div class="field"><label class="field-label">Conditions, if relevant</label><div class="chips" id="condition-chips" role="group" aria-label="Weather conditions"></div></div><div class="range-field"><div class="range-head"><label for="warmth">How warm should it feel?</label><output for="warmth" id="warmth-output"></output></div><input id="warmth" data-key="warmth" type="range" min="1" max="5" step="1"><div class="range-labels"><span>Very light</span><span>Medium</span><span>Heavily insulated</span></div></div><details><summary>Add an expected temperature</summary><div class="field"><label class="field-label" for="temperature_c">Temperature in °C (optional)</label><input id="temperature_c" data-key="temperature_c" type="number" min="-40" max="55" step="0.5" placeholder="Leave blank if unknown"></div></details></div></article>
<article class="card" data-group="era"><div class="card-head"><div><h3>Time period fashion</h3><p class="helper">Which era influences do you enjoy? Choose as many as you like.</p></div><label class="flex"><input type="checkbox" data-flex="era">Open to any</label></div><div class="group-body"><div class="chips" id="era-chips" role="group" aria-label="Fashion eras"></div><p class="note">These describe style influences, rather than when a garment was made.</p></div></article>
</section>
<section class="survey-page" data-page="1" hidden><div class="page-title"><h2 tabindex="-1">Make it feel like you.</h2><p>Choose a palette, a silhouette and a dress-code target.</p></div>
<article class="card" data-group="color"><div class="card-head"><div><h3>Color &amp; contrast</h3><p class="helper">Pick up to four colors you like wearing.</p></div><label class="flex"><input type="checkbox" data-flex="color">Open to any</label></div><div class="group-body"><div id="palette" class="palette"></div><div class="range-field"><div class="range-head"><label for="contrast">Contrast between pieces</label><output for="contrast" id="contrast-output"></output></div><input type="range" min="0" max="1" step="0.05" id="contrast" data-key="contrast"><div class="range-labels"><span>Similar lightness</span><span>Strong light / dark contrast</span></div></div><p class="note">A lightness preference, separate from whether colors match aesthetically.</p></div></article>
<article class="card" data-group="proportion"><div class="card-head"><div><h3>Pants-to-shirt proportion</h3><p class="helper">How long should the visible pants look compared with the shirt?</p></div><label class="flex"><input type="checkbox" data-flex="proportion">Open to any</label></div><div class="group-body"><div class="range-field"><div class="range-head"><label for="pants_shirt_ratio">Visible shirt : pants</label><output for="pants_shirt_ratio" id="pants_shirt_ratio-output"></output></div><input type="range" min="0.5" max="3" step="0.1" id="pants_shirt_ratio" data-key="pants_shirt_ratio"><div class="range-labels"><span>Longer shirt</span><span>Longer pants / shorter top</span></div></div><p class="note">Measured on the same body layout. A 1 : 2 ratio gives the pants twice the visible length.</p></div></article>
<article class="card" data-group="formality"><div class="card-head"><div><h3>Formality level</h3><p class="helper">Fine-tune the dress code for your occasion.</p></div><label class="flex"><input type="checkbox" data-flex="formality">Open to any</label></div><div class="group-body"><div class="range-field"><div class="range-head"><label for="formality">Dress-code scale</label><output for="formality" id="formality-output"></output></div><input type="range" min="1" max="10" step="1" id="formality" data-key="formality"><div class="range-labels"><span>1 · Loungewear</span><span>5 · Smart casual</span><span>10 · White tie</span></div></div></div></article>
</section>
<section class="survey-page" data-page="2" hidden><div class="page-title"><h2 tabindex="-1">Scan your proportions.</h2><p>Optional. Measure body proportions from a photo or your camera, and estimate body composition. You can skip this section.</p></div>
<div id="body-unavailable" class="status error" hidden></div>
<article class="card"><div class="card-head"><div><h3>About you</h3><p class="helper">Your height turns scan distances into centimeters or inches. The body-fat equations also need to know which published version to use.</p></div></div>
<div class="grid three"><div class="field"><label class="field-label" for="height-input" id="height-label">Your height (cm)</label><input type="number" id="height-input" min="0" step="0.5" inputmode="decimal"></div><div class="field"><label class="field-label" for="unit-select">Units</label><select id="unit-select"><option value="cm">Centimeters</option><option value="in">Inches</option></select></div><div class="field"><label class="field-label" for="formula-sex">Body-fat equation</label><select id="formula-sex"><option value="">Not set</option><option value="Female">Female equation</option><option value="Male">Male equation</option></select></div></div>
<p class="note">The U.S. Navy and Relative Fat Mass equations were fitted separately for female and male bodies. Leave it unset to skip body-fat estimates.</p></article>
<article class="card" id="scan-card"><div class="card-head"><div><h3>Body scanner</h3><p class="helper">A front view measures proportions and widths. Add a side view for depths, which completes the circumferences used for body-fat estimates.</p></div></div>
<div class="scan-slots" role="group" aria-label="Scan view"><button type="button" class="slot" data-view="front" aria-pressed="true"><div class="t">1 · Front view</div><div class="d" id="slot-front">Not scanned</div></button><button type="button" class="slot" data-view="side" aria-pressed="false"><div class="t">2 · Side view</div><div class="d" id="slot-side">Not scanned</div></button></div>
<div class="scan-toolbar"><div class="seg" role="group" aria-label="Image source"><button type="button" data-source="photo" aria-pressed="true">Upload photo</button><button type="button" data-source="camera" aria-pressed="false">Camera</button></div><p class="note" id="view-tip"></p></div>
<div id="photo-pane"><div class="dropzone" id="dropzone"><button type="button" class="button" id="photo-button">Choose a full-body photo</button><span>or drop it here · JPG, PNG or WebP up to 20 MB · one person, head to feet</span><input type="file" id="photo-input" accept="image/jpeg,image/png,image/webp" hidden></div></div>
<div id="camera-pane" hidden><div class="stage" id="camera-stage"><div class="mirror" id="mirror-box"><video id="camera-video" playsinline muted hidden></video><canvas class="overlay" id="camera-overlay"></canvas></div><div class="camera-empty" id="camera-empty">Start the camera, then step back until your whole body is in view.</div><div class="stage-msg" id="camera-msg" hidden></div><div class="countdown" id="countdown" hidden></div></div>
<div class="controls"><button type="button" class="button" id="camera-start">Start camera</button><button type="button" class="button secondary" id="camera-stop" disabled>Stop camera</button><label>Self-timer <select id="camera-timer"><option value="0">Off</option><option value="3">3 s</option><option value="5" selected>5 s</option><option value="10">10 s</option></select></label><button type="button" class="button" id="camera-capture" disabled>Capture front view</button></div>
<div class="metrics" id="live-metrics"></div>
<p class="note">The preview is mirrored like a selfie; the capture is not. The live overlay shows points and ratios a few times per second; capture a frame to measure outlines and lengths. Video is not recorded and no audio is requested.</p></div>
<p class="note" id="scan-progress" role="status" aria-live="polite" hidden></p>
<details><summary>Advanced: minimum landmark score</summary><div class="range-field"><div class="range-head"><label for="threshold">Use points with a model score of at least</label><output for="threshold" id="threshold-out">0.60</output></div><input type="range" id="threshold" min="0.2" max="0.95" step="0.05" value="0.6"><p class="note">A review filter, not an accuracy guarantee. Points below it are left out unless you tick “Checked” in the point review.</p></div></details>
</article>
<p class="side-note" id="saved-note" hidden></p>
<article class="card" id="review-card" hidden><div class="card-head"><div><h3 id="review-title">Front view</h3><p class="helper">Check the colored guide lines on the photo and move any that are off.</p></div><div class="seg" role="group" aria-label="Overlay layers"><button type="button" data-layer="skeleton" aria-pressed="true">Points</button><button type="button" data-layer="outline" aria-pressed="true">Outline</button><button type="button" data-layer="guides" aria-pressed="true">Guides</button></div></div>
<div class="stage"><canvas id="scan-canvas" role="img" aria-label="Scanned photo with body points, outline and guide lines"></canvas></div>
<p class="note" id="outline-status"></p>
<div class="metrics" id="ratio-metrics"></div>
<div class="grid" style="margin-top:22px"><div><h4>Height scale</h4><p class="note" style="margin-top:2px">Place the dashed lines at the top of the head and the soles of the feet.</p><div class="guide-row"><label for="head-guide">Head top</label><input type="range" id="head-guide" min="0" max="100" step="1"><output id="head-out"></output></div><div class="guide-row"><label for="sole-guide">Soles</label><input type="range" id="sole-guide" min="0" max="100" step="1"><output id="sole-out"></output></div><label class="check"><input type="checkbox" id="height-confirm">I checked the head-top and soles lines</label><p class="note" id="scale-status"></p></div>
<div><h4>Outline levels</h4><p class="note" style="margin-top:2px">Neck below the chin, chest below the armpits, natural waist, abdomen at the navel, hips at the widest point.</p><div id="guide-controls"></div></div></div>
<details><summary>Review or correct body points</summary><p class="note">X increases to the right; Y increases downward. L/R mean the person's own left/right. Tick “Checked” after verifying a point to use it even with a low model score.</p><div class="table-scroll"><table class="compact"><thead><tr><th>Point</th><th>X (px)</th><th>Y (px)</th><th>Score</th><th>Checked</th></tr></thead><tbody id="points-body"></tbody></table></div></details>
<details><summary>Lengths and outline measurements</summary><div class="table-scroll"><table><thead><tr><th>Body part</th><th>Pixels</th><th id="length-unit-head">Length</th><th>Status</th></tr></thead><tbody id="lengths-body"></tbody></table></div><div class="table-scroll"><table><thead><tr><th>Level</th><th>Guide Y</th><th>Span (px)</th><th id="span-unit-head">Span</th><th>Status</th></tr></thead><tbody id="outline-body"></tbody></table></div></details>
<div class="downloads"><button type="button" class="button secondary" id="dl-ratios">Ratio diagram (PNG)</button><button type="button" class="button secondary" id="dl-outline">Outline diagram (PNG)</button><button type="button" class="button secondary" id="dl-scan-csv">Scan details (CSV)</button><button type="button" class="quiet" id="remove-scan">Remove this scan</button></div></article>
<article class="card" id="composition-card"><div class="card-head"><div><h3>Body composition estimate</h3><p class="helper">Circumferences from your front and side scans, or from a tape measure, go into published body-fat equations.</p></div></div><div id="composition-body"></div>
<details><summary>Use tape measurements (more accurate)</summary><p class="note">Measure snugly without compressing the skin: neck just below the larynx, chest under the armpits, natural waist at the narrowest point, abdomen at the navel, hips at the widest point. Tape values replace photo values.</p><div class="grid five" id="tape-inputs"></div></details></article>
</section>
<section class="survey-page" data-page="3" hidden><div class="page-title"><h2 tabindex="-1">Comfort is in the details.</h2><p>Set your preferences for size, fit, fabric and coverage.</p></div>
<article class="card" data-group="size"><div class="card-head"><div><h3>Size &amp; fabric thickness</h3><p class="helper">Tell us your preferred size label and how you like clothes to fit.</p></div><label class="flex"><input type="checkbox" data-flex="size">Open to any</label></div><div class="group-body"><div class="grid"><div class="field"><label class="field-label" for="size">Usual size label</label><select id="size" data-key="size"></select></div><div class="field"><label class="field-label" for="fit">Preferred fit</label><select id="fit" data-key="fit"></select></div></div><div class="field" id="custom-size-field" hidden><label class="field-label" for="custom_size">Your size label</label><input type="text" id="custom_size" data-key="custom_size" maxlength="32" placeholder="For example, US 8 or waist 32 in"></div><div class="range-field"><div class="range-head"><label for="thickness">Preferred fabric thickness</label><output for="thickness" id="thickness-output"></output></div><input type="range" min="1" max="5" step="1" id="thickness" data-key="thickness"><div class="range-labels"><span>Airy / thin</span><span>Medium</span><span>Substantial / padded</span></div></div><p class="note">Body measurements now come from the Body scan section.</p></div></article>
<article class="card" data-group="texture"><div class="card-head"><div><h3>Texture &amp; sheen</h3><p class="helper">Choose the fabric appearance you prefer.</p></div><label class="flex"><input type="checkbox" data-flex="texture">Open to any</label></div><div class="group-body"><div class="range-field"><div class="range-head"><label for="roughness">Texture</label><output id="roughness-output"></output></div><input type="range" id="roughness" data-key="roughness" min="1" max="5" step="1"><div class="range-labels"><span>Smooth</span><span>Textured</span></div></div><div class="range-field"><div class="range-head"><label for="sheen">Sheen</label><output id="sheen-output"></output></div><input type="range" id="sheen" data-key="sheen" min="1" max="5" step="1"><div class="range-labels"><span>Matte</span><span>Glossy</span></div></div></div></article>
<article class="card" data-group="structure"><div class="card-head"><div><h3>Structure &amp; drape</h3><p class="helper">Choose the fabric appearance you prefer.</p></div><label class="flex"><input type="checkbox" data-flex="structure">Open to any</label></div><div class="group-body"><div class="range-field"><div class="range-head"><label for="rigidity">Structure</label><output id="rigidity-output"></output></div><input type="range" id="rigidity" data-key="rigidity" min="1" max="5" step="1"><div class="range-labels"><span>Flowing</span><span>Structured</span></div></div></div></article>
<article class="card" data-group="coverage"><div class="card-head"><div><h3>Skin exposure &amp; coverage</h3><p class="helper">Approximately how much coverage would feel right?</p></div><label class="flex"><input type="checkbox" data-flex="coverage">Open to any</label></div><div class="group-body"><div class="range-field"><div class="range-head"><label for="coverage">Coverage target</label><output for="coverage" id="coverage-output"></output></div><input type="range" min="0" max="100" step="5" id="coverage" data-key="coverage"><div class="range-labels"><span>Less coverage</span><span>More coverage</span></div></div><p class="note">An approximate target for torso, arms and legs, excluding face, hands and feet. This is a preference, not a measurement from a photo.</p></div></article>
<article class="card"><div class="card-head"><div><h3>What matters most?</h3><p class="helper">Choose up to three priorities. You can also leave this open.</p></div></div><div class="chips" id="priority-chips" role="group" aria-label="Matching priorities"></div></article>
</section>
<div class="footer-nav"><button type="button" class="button secondary" id="back-button">Back</button><span class="step-count" id="step-count">Section 1 of 4</span><button type="button" class="button" id="next-button">Continue</button><button type="submit" class="button" id="submit-button" hidden>Finish survey &amp; save answers</button></div>
</form></div>
<section id="result-view" hidden><div class="result-hero"><div class="eyebrow">Your preferences, brought together</div><h2 tabindex="-1">Your style profile is ready.</h2><p id="result-context"></p><p>Your completed answers have been saved temporarily.</p><div class="downloads"><button class="button" id="download-json" type="button">Download profile</button><button class="button secondary" id="download-csv" type="button">Download matrix CSV</button><button class="button secondary" id="download-body-csv" type="button" hidden>Download body scan CSV</button><button class="quiet" id="edit-button" type="button">Edit answers</button></div></div><div class="result-grid" id="result-grid"></div><details class="card" style="margin-top:18px"><summary>Explore the matrix &amp; MATLAB exports</summary><p class="matrix-note" id="matrix-description"></p><div class="matrix-scroll"><table><thead><tr><th>Feature</th><th>Target</th><th>Use</th><th>Weight</th></tr></thead><tbody id="matrix-body"></tbody></table></div><p class="matrix-note">The JSON profile includes original answers, color values, the normalized row, active fields, weights and body scan results. The matrix CSV contains the normalized row; the body scan CSV contains measurements and estimates. The included MATLAB loader reads the complete JSON profile.</p></details><p class="rubric">These scales are project definitions. Body scan values are 2D photo estimates and published-equation estimates, not medical measurements. MATLAB must process the clothing catalog before recommendations appear in the studio.</p></section>
</main>
<aside class="sidebar"><div class="direction"><div class="eyebrow">Your direction</div><h2 id="side-occasion"></h2><p id="side-weather"></p><div class="sketch" aria-label="Illustrative shirt and pants proportion"><div class="sketch-body"><div class="sketch-top" id="sketch-top"></div><div class="sketch-bottom" id="sketch-bottom"></div></div><span class="sketch-label">Proportion sketch</span></div><div class="mini-palette" id="mini-palette" aria-label="Preferred palette"></div><dl><div><dt>Era</dt><dd id="side-era"></dd></div><div><dt>Shirt : pants</dt><dd id="side-ratio"></dd></div><div><dt>Formality</dt><dd id="side-formality"></dd></div><div><dt>Coverage</dt><dd id="side-coverage"></dd></div><div><dt>Body scan</dt><dd id="side-body"></dd></div></dl></div><p class="side-note"><strong>A starting point for your wardrobe.</strong><br>This survey captures your preferences. The sketch illustrates proportions; it is not a clothing recommendation.</p></aside>
</div><footer class="app-footer"><span>Style Compass · Outfit preference survey</span><span>Your answers and photos stay in this browser and the local Python app.</span></footer>
</div>
<script>
'use strict';
const CONFIG=__APP_CONFIG__;
const LAST_STEP=3;
const clone=x=>JSON.parse(JSON.stringify(x));
const $=id=>document.getElementById(id);
let state=clone(CONFIG.defaults),step=0,profile=null;
function mergeState(p){const body=p.body_scan||{};state={...clone(CONFIG.defaults),...p,body_scan:{...clone(CONFIG.defaults.body_scan),...body,tape_cm:{...CONFIG.defaults.body_scan.tape_cm,...(body.tape_cm||{})}}}}
function loadDraft(){try{const raw=sessionStorage.getItem('style-compass-draft-v5');if(raw)mergeState(JSON.parse(raw))}catch(e){}}

loadDraft();
function saveDraft(){try{sessionStorage.setItem('style-compass-draft-v5',JSON.stringify(state))}catch(e){}}
function status(message,error=false){$('status').textContent=message;$('status').hidden=!message;$('status').className='status'+(error?' error':'')}
function button(text,handler,classes='chip'){const el=document.createElement('button');el.type='button';el.className=classes;el.textContent=text;el.addEventListener('click',handler);return el}
function fillSelect(id,values){$(id).replaceChildren(...values.map(value=>{const option=document.createElement('option');option.value=value;option.textContent=value;return option}))}
function drawChips(id,options,key,labels=null){const container=$(id);container.replaceChildren(...options.map(value=>{const el=button(labels?labels[value]:value,()=>{const list=state[key];if(list.includes(value))state[key]=list.filter(x=>x!==value);else{if(key==='priorities'&&list.length>=3){status('Choose up to three priorities. Remove one to add another.');return}if(key==='conditions'){if(value==='Dry')state[key]=list.filter(x=>x!=='Rain'&&x!=='Snow');if(value==='Rain'||value==='Snow')state[key]=list.filter(x=>x!=='Dry')}state[key].push(value)}status('');drawChips(id,options,key,labels);update();});el.setAttribute('aria-pressed',String(state[key].includes(value)));return el}));applyFlex()}
function drawPalette(){const elements=state.colors.map((color,index)=>{const slot=document.createElement('div');slot.className='color-slot';const input=document.createElement('input');input.type='color';input.value=color;input.setAttribute('aria-label','Preferred color '+(index+1));const code=document.createElement('code');code.textContent=color.toUpperCase();input.addEventListener('input',()=>{state.colors[index]=input.value.toUpperCase();code.textContent=state.colors[index];update()});const remove=button('×',()=>{state.colors.splice(index,1);drawPalette();update()},'remove-color');remove.setAttribute('aria-label','Remove color '+(index+1));slot.append(input,code,remove);return slot});if(state.colors.length<4)elements.push(button('+ Add color',()=>{state.colors.push('#547A6A');drawPalette();update()},'add-color'));$('palette').replaceChildren(...elements);applyFlex()}
function applyFlex(){document.querySelectorAll('[data-group]').forEach(card=>{const inactive=state.flexible_groups.includes(card.dataset.group);card.querySelector('.group-body').classList.toggle('disabled',inactive);card.querySelectorAll('.group-body input,.group-body select,.group-body button').forEach(el=>el.disabled=inactive);card.querySelector('[data-flex]').checked=inactive})}
function populate(){for(const [id,key] of Object.entries({occasion:'occasions',weather:'weather',season:'seasons',size:'sizes',fit:'fits'}))fillSelect(id,CONFIG[key]);document.querySelectorAll('[data-key]').forEach(el=>el.value=state[el.dataset.key]??'');drawChips('era-chips',CONFIG.eras,'eras');drawChips('condition-chips',CONFIG.conditions,'conditions');drawChips('priority-chips',Object.keys(CONFIG.groups),'priorities',CONFIG.groups);drawPalette();fillBodyInputs();update()}
function bodySideText(){const b=state.body_scan,parts=[];if(b.front)parts.push('front');if(b.side)parts.push('side');if(Object.values(b.tape_cm).some(v=>v!=null))parts.push('tape');return parts.length?parts.join(' + '):'Not scanned'}
function update(){const formats={warmth:v=>v+'/5',thickness:v=>v+'/5',pants_shirt_ratio:v=>'1 : '+Number(v).toFixed(1),contrast:v=>Math.round(v*100)+'%',formality:v=>v+'/10',coverage:v=>v+'% covered',roughness:v=>v+'/5',sheen:v=>v+'/5',rigidity:v=>v+'/5'};for(const [key,format] of Object.entries(formats))$(key+'-output').textContent=format(state[key]);$('custom-size-field').hidden=state.size!=='Custom';$('side-occasion').textContent=state.occasion;$('side-weather').textContent=state.flexible_groups.includes('weather')?'Open to any weather':state.weather+' weather · warmth '+state.warmth+'/5';$('side-era').textContent=state.flexible_groups.includes('era')?'Open to any':state.eras.join(', ')||'Any era';$('side-ratio').textContent=state.flexible_groups.includes('proportion')?'Open to any':'1 : '+Number(state.pants_shirt_ratio).toFixed(1);$('side-formality').textContent=state.flexible_groups.includes('formality')?'Open to any':state.formality+'/10';$('side-coverage').textContent=state.flexible_groups.includes('coverage')?'Open to any':state.coverage+'%';$('side-body').textContent=bodySideText();const flexibleColor=state.flexible_groups.includes('color');$('sketch-top').style.background=flexibleColor?'#8490ad':state.colors[0]||'#8490ad';$('sketch-bottom').style.background=flexibleColor?'#c4cadd':state.colors[1]||'#c4cadd';$('sketch-top').style.height=(180/(1+state.pants_shirt_ratio))+'px';$('sketch-bottom').style.height=(180*state.pants_shirt_ratio/(1+state.pants_shirt_ratio))+'px';$('mini-palette').replaceChildren(...(flexibleColor?[]:state.colors).map(color=>{const swatch=document.createElement('span');swatch.className='mini-swatch';swatch.style.background=color;swatch.title=color;return swatch}));applyFlex();saveDraft()}
function showStep(next,focus=true){step=Math.min(LAST_STEP,Math.max(0,next));if(step!==2)stopCamera();document.querySelectorAll('[data-page]').forEach(el=>el.hidden=Number(el.dataset.page)!==step);document.querySelectorAll('[data-step]').forEach(el=>{const current=Number(el.dataset.step);el.classList.toggle('active',current===step);el.classList.toggle('done',current<step);if(current===step)el.setAttribute('aria-current','step');else el.removeAttribute('aria-current')});$('back-button').style.visibility=step?'visible':'hidden';$('next-button').hidden=step===LAST_STEP;$('next-button').textContent=step===2&&!state.body_scan.front&&!state.body_scan.side?'Skip for now':'Continue';$('submit-button').hidden=step!==LAST_STEP;$('step-count').textContent='Section '+(step+1)+' of '+(LAST_STEP+1);if(step===2)drawScan();if(focus){document.querySelector('[data-page="'+step+'"] h2').focus({preventScroll:true});window.scrollTo({top:180,behavior:'smooth'})}}
async function createProfile(preferences){const response=await fetch('/api/profile',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(preferences)});const result=await response.json();if(!response.ok)throw Error(result.error||'Could not create your profile.');return result}
function showProfile(result){profile=result;stopCamera();$('survey-view').hidden=true;$('result-view').hidden=false;$('result-context').textContent=result.preferences.occasion+' · '+result.preferences.weather+' weather';$('result-grid').replaceChildren(...result.summary.map(item=>{const card=document.createElement('article');card.className='result-card'+(item.active?'':' inactive')+(item.group==='body'?' wide':'');for(const [className,text] of [['name',item.label],['value',item.value],['detail',item.detail]]){const el=document.createElement('div');el.className=className;el.textContent=text;card.append(el)}return card}));$('download-body-csv').hidden=!result.body.values.some(v=>v!==null);const m=result.matrix;$('matrix-description').textContent='One survey row, '+m.feature_names.length+' numeric features; '+m.active_mask.filter(Boolean).length+' active. Values are normalized to 0–1. Groups with no preference have zero matching weight. Body scan values are kept separately in the JSON profile.';$('matrix-body').replaceChildren(...m.feature_names.map((name,index)=>{const row=document.createElement('tr');[name,m.values[0][index].toFixed(4),m.active_mask[index]?'Yes':'Skip',m.weights[index].toFixed(4)].forEach((value,i)=>{const cell=document.createElement('td');cell.textContent=value;if(i===1||i===3)cell.className='value';row.append(cell)});return row}));status('');$('result-view').querySelector('h2').focus({preventScroll:true});window.scrollTo({top:120,behavior:'smooth'})}
function download(filename,content,type){const blob=content instanceof Blob?content:new Blob([content],{type});const url=URL.createObjectURL(blob);const a=document.createElement('a');a.href=url;a.download=filename;document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),30000)}

/* ---------- Body scan ---------- */
const BODY=CONFIG.body,LEVELS=Object.keys(BODY.levels),VIEWS=['front','side'];
const LEVEL_COLORS={neck:'#7A5AF8',chest:'#0096C7',waist:'#37A36A',abdomen:'#E58B16',hips:'#D1498E'};
const SKELETON=[['left_shoulder','right_shoulder','#0096C7'],['left_hip','right_hip','#D1498E'],['left_shoulder','left_hip','#E58B16'],['right_shoulder','right_hip','#E58B16'],['left_shoulder','left_elbow','#8875D1'],['right_shoulder','right_elbow','#8875D1'],['left_elbow','left_wrist','#8875D1'],['right_elbow','right_wrist','#8875D1'],['left_hip','left_knee','#37A36A'],['right_hip','right_knee','#37A36A'],['left_knee','left_ankle','#37A36A'],['right_knee','right_ankle','#37A36A']];
const VIEW_TIPS={front:'Front view: face the camera, whole body in frame, arms held a little away from your torso, fitted clothing.',side:'Side view: turn 90°, whole body in frame, arms hanging naturally at your sides, standing straight.'};
const scanUI={view:'front',source:'photo',threshold:0.6,unit:'cm',layers:{skeleton:true,outline:true,guides:true},scans:{front:null,side:null},available:false,estimate:null,estimateError:'',estimateSeq:0,timers:{},busy:false};
try{if(localStorage.getItem('style-compass-unit')==='in')scanUI.unit='in'}catch(e){}
const cam={stream:null,running:false,busy:false,loop:null,counting:false};
const sleep=ms=>new Promise(resolve=>setTimeout(resolve,ms));
const toUnit=cm=>scanUI.unit==='in'?cm/2.54:cm;
const fromUnit=value=>scanUI.unit==='in'?value*2.54:value;
function fmtLen(cm,digits=1){return cm==null?'—':toUnit(cm).toFixed(digits)+' '+scanUI.unit}
function fmtRatio(value,digits=2){return value==null?'—':Number(value).toFixed(digits)}
function el(tag,props={},...children){const node=document.createElement(tag);for(const [key,value] of Object.entries(props)){if(key==='class')node.className=value;else if(key==='text')node.textContent=value;else node.setAttribute(key,value)}node.append(...children);return node}
function table(heads,rows){return el('div',{class:'table-scroll'},el('table',{},el('thead',{},el('tr',{},...heads.map(h=>el('th',{text:h})))),el('tbody',{},...rows)))}
function pointLabel(name){const words=name.split('_');return words[0][0].toUpperCase()+words[0].slice(1)+' '+words.slice(1).join(' ')+' ('+BODY.landmarks[name]+')'}
async function api(path,body,type='application/json'){const response=await fetch(path,{method:'POST',headers:{'Content-Type':type},body:type==='application/json'?JSON.stringify(body):body});const contentType=response.headers.get('Content-Type')||'';if(contentType.includes('application/json')){const result=await response.json();if(!response.ok)throw Error(result.error||'The request failed.');return result}if(!response.ok)throw Error('The request failed ('+response.status+').');return response.blob()}
function loadImage(src){return new Promise((resolve,reject)=>{const img=new Image();img.onload=()=>resolve(img);img.onerror=()=>reject(Error('Could not display the scanned image.'));img.src=src})}
function scanMessage(text,error=false){const node=$('scan-progress');node.textContent=text;node.hidden=!text;node.className=error?'status error':'note'}
function currentScan(){return scanUI.scans[scanUI.view]}
function seg(ctx,x1,y1,x2,y2){ctx.beginPath();ctx.moveTo(x1,y1);ctx.lineTo(x2,y2);ctx.stroke()}
function dot(ctx,x,y,r,fill,stroke='#172A3A',width=1.5){ctx.beginPath();ctx.arc(x,y,r,0,Math.PI*2);ctx.fillStyle=fill;ctx.fill();ctx.lineWidth=width;ctx.strokeStyle=stroke;ctx.stroke()}
function tag(ctx,text,x,y,bg,fs,u){const w=ctx.measureText(text).width+u*8;ctx.fillStyle=bg;ctx.beginPath();if(ctx.roundRect)ctx.roundRect(x,y,w,fs+u*6,u*3);else ctx.rect(x,y,w,fs+u*6);ctx.fill();ctx.fillStyle='#fff';ctx.fillText(text,x+u*4,y+u*3)}
function drawSkeleton(ctx,rows,isOk,u){const points={};rows.forEach(row=>points[row.landmark]=row);for(const [a,b,color] of SKELETON){if(!points[a]||!points[b])continue;ctx.strokeStyle='#172A3A';ctx.lineWidth=u*3.4;seg(ctx,points[a].x_px,points[a].y_px,points[b].x_px,points[b].y_px);ctx.strokeStyle=color;ctx.lineWidth=u*2;seg(ctx,points[a].x_px,points[a].y_px,points[b].x_px,points[b].y_px)}for(const row of rows)dot(ctx,row.x_px,row.y_px,u*2.8,isOk(row)?'#FFFFFF':'#A5A5A5','#172A3A',u)}
function drawScan(){const scan=currentScan();if(!scan||$('review-card').hidden)return;const canvas=$('scan-canvas'),ctx=canvas.getContext('2d');if(canvas.width!==scan.width||canvas.height!==scan.height){canvas.width=scan.width;canvas.height=scan.height}ctx.drawImage(scan.img,0,0);const W=scan.width,u=Math.max(1.5,W/450),fs=Math.max(12,Math.round(W/48));ctx.font='700 '+fs+'px system-ui,-apple-system,"Segoe UI",sans-serif';ctx.textBaseline='top';if(scanUI.layers.outline&&scan.maskImg)ctx.drawImage(scan.maskImg,0,0);const result=scan.result;if(scanUI.layers.skeleton){const ok=new Set(result?result.points_ok:[]);drawSkeleton(ctx,scan.rows,row=>result?ok.has(row.landmark):true,u)}if(scanUI.layers.guides){const hc=scan.confirmed?'#00A3B5':'#E08A00';for(const [key,label] of [['head_y','Head top'],['sole_y','Soles']]){const y=scan[key];ctx.save();ctx.setLineDash([u*6,u*4]);ctx.strokeStyle=hc;ctx.lineWidth=u*1.6;seg(ctx,0,y,W,y);ctx.restore();tag(ctx,label,u*4,key==='head_y'?y+u*3:y-fs-u*9,scan.confirmed?'#007B8A':'#B56B00',fs,u)}LEVELS.forEach((level,index)=>{const y=scan.guides[level],color=LEVEL_COLORS[level];ctx.save();ctx.globalAlpha=.65;ctx.strokeStyle=color;ctx.lineWidth=u;seg(ctx,0,y,W,y);ctx.restore();const section=result&&result.outline.sections[level];if(section&&section.edges&&section.guide_y===y){ctx.strokeStyle=color;ctx.lineWidth=u*3;seg(ctx,section.edges[0],y,section.edges[1],y);for(const x of section.edges)dot(ctx,x,y,u*3.2,color,'#fff',u)}const text=(index+1)+' '+BODY.levels[level];tag(ctx,text,W-ctx.measureText(text).width-u*14,y-fs/2-u*3,color,fs,u)})}}
function settingsFor(scan){return{scan_id:scan.scan_id,rows:scan.rows.map(row=>({landmark:row.landmark,x_px:row.x_px,y_px:row.y_px,manually_checked:row.manually_checked})),threshold:scanUI.threshold,guides:scan.guides,head_y:scan.head_y,sole_y:scan.sole_y,height_cm:state.body_scan.height_cm,height_confirmed:scan.confirmed,unit:scanUI.unit}}
function scheduleMeasure(view,delay=200){clearTimeout(scanUI.timers[view]);scanUI.timers[view]=setTimeout(()=>remeasure(view),delay)}
async function remeasure(view){const scan=scanUI.scans[view];if(!scan)return;const seq=scan.seq=(scan.seq||0)+1;try{const result=await api('/api/body/measure',settingsFor(scan));if(seq!==scan.seq||scanUI.scans[view]!==scan)return;scan.result=result;state.body_scan[view]=result.summary;update();if(view===scanUI.view)renderReview();else updateSlots();scheduleEstimate()}catch(error){if(scanUI.scans[view]!==scan)return;scanMessage(error.message,true);if(/no longer in memory/.test(error.message)){scanUI.scans[view]=null;renderReview()}}}
function scheduleEstimate(delay=250){clearTimeout(scanUI.timers.estimate);scanUI.timers.estimate=setTimeout(refreshEstimate,delay)}
async function refreshEstimate(){const seq=++scanUI.estimateSeq;try{const result=await api('/api/body/estimate',state.body_scan);if(seq!==scanUI.estimateSeq)return;scanUI.estimate=result;scanUI.estimateError=''}catch(error){if(seq!==scanUI.estimateSeq)return;scanUI.estimate=null;scanUI.estimateError=error.message}renderComposition()}
function updateSlots(){for(const view of VIEWS){const scan=scanUI.scans[view],saved=state.body_scan[view];let text='Not scanned';if(scan&&!scan.result)text='Measuring…';else if(saved){const values=view==='front'?Object.values(saved.ratios):Object.values(saved.depths_cm);const count=values.filter(v=>v!=null).length;text=(saved.source==='camera'?'Camera':'Photo')+' · '+(view==='front'?count+'/3 ratios':count+'/5 depths')+(saved.calibrated?' · '+scanUI.unit+' ✓':' · needs height scale')+(scan?'':' · saved')}$('slot-'+view).textContent=text}$('camera-capture').textContent='Capture '+scanUI.view+' view';if(step===2)$('next-button').textContent=!state.body_scan.front&&!state.body_scan.side?'Skip for now':'Continue'}
function renderReview(){updateSlots();const view=scanUI.view,scan=currentScan(),saved=state.body_scan[view];$('review-card').hidden=!scan;const note=$('saved-note');note.hidden=!!scan||!saved;if(!scan&&saved)note.textContent='Your saved '+view+' view result is part of your profile (the photo itself is not kept). Scan again to review or adjust it.';if(!scan)return;$('review-title').textContent=(view==='front'?'Front':'Side')+' view · '+(scan.source==='camera'?'camera capture':'photo');for(const level of LEVELS){const input=$('guide-'+level);input.max=String(scan.height-1);input.value=String(scan.guides[level]);$('guide-'+level+'-out').textContent='y '+scan.guides[level]}for(const key of ['head_y','sole_y']){const input=$(key==='head_y'?'head-guide':'sole-guide');input.max=String(scan.height-1);input.value=String(scan[key])}$('height-confirm').checked=scan.confirmed;$('height-confirm').disabled=state.body_scan.height_cm==null;syncHeightOutputs(scan);drawScan();renderMetrics();renderTables()}
function syncHeightOutputs(scan){$('head-out').textContent='y '+scan.head_y;$('sole-out').textContent='y '+scan.sole_y;const r=scan.result;$('scale-status').textContent=state.body_scan.height_cm==null?'Enter your height in “About you” to use '+scanUI.unit+'.':r?(r.scale.status==='available'?'Height scale set; '+scanUI.unit+' values are available.':r.scale.status):''}
function renderMetrics(){const scan=currentScan(),r=scan&&scan.result,box=$('ratio-metrics');if(!r){box.replaceChildren(el('p',{class:'note',text:'Measuring…'}));return}let items;if(scan.view==='front')items=Object.entries(BODY.ratios).map(([key,label])=>[label,fmtRatio(r.ratios[key],3),r.ratios[key]==null?r.ratio_statuses[key]:'Unitless 2D estimate']);else items=['waist','abdomen','hips'].map(level=>{const s=r.outline.sections[level];return[BODY.levels[level]+' depth',s.span_cm!=null?fmtLen(s.span_cm):s.span_px!=null?s.span_px.toFixed(0)+' px':'—',s.span_px==null?s.status:s.span_cm==null?'Confirm the height scale for '+scanUI.unit:'Side outline depth']});box.replaceChildren(...items.map(([k,v,s])=>el('div',{class:'metric'},el('div',{class:'k',text:k}),el('div',{class:'v',text:v}),el('div',{class:'s',text:s}))));$('outline-status').textContent='Outline: '+r.outline.status+(r.outline.notes.length?' — '+r.outline.notes[0]:'');syncHeightOutputs(scan)}
function cells(values,numeric=[]){return el('tr',{},...values.map((value,i)=>el('td',{class:numeric.includes(i)?'value':i===values.length-1?'wrap':'',text:value})))}
function renderTables(){const scan=currentScan(),r=scan&&scan.result;if(!r)return;$('length-unit-head').textContent='Length ('+scanUI.unit+')';$('span-unit-head').textContent='Span ('+scanUI.unit+')';$('lengths-body').replaceChildren(...Object.values(r.lengths).map(x=>cells([x.label,x.px==null?'—':x.px.toFixed(1),fmtLen(x.cm),x.status!=='available'?x.status:x.cm==null?'Needs height scale':'OK'],[1,2])));$('outline-body').replaceChildren(...LEVELS.map(level=>{const s=r.outline.sections[level];return cells([BODY.levels[level],String(s.guide_y),s.span_px==null?'—':s.span_px.toFixed(1),fmtLen(s.span_cm),s.status],[1,2,3])}))}
function buildPointTable(){const scan=currentScan(),body=$('points-body');if(!scan){body.replaceChildren();return}body.replaceChildren(...scan.rows.map(row=>{const x=el('input',{type:'number',step:'1',min:'0',max:String(scan.width-1),'aria-label':pointLabel(row.landmark)+' X'});const y=el('input',{type:'number',step:'1',min:'0',max:String(scan.height-1),'aria-label':pointLabel(row.landmark)+' Y'});const check=el('input',{type:'checkbox','aria-label':pointLabel(row.landmark)+' checked'});x.value=String(Math.round(row.x_px));y.value=String(Math.round(row.y_px));check.checked=row.manually_checked;const apply=()=>{const xv=Number(x.value),yv=Number(y.value),okX=x.value!==''&&xv>=0&&xv<=scan.width-1,okY=y.value!==''&&yv>=0&&yv<=scan.height-1;x.classList.toggle('invalid',!okX);y.classList.toggle('invalid',!okY);if(okX&&okY){row.x_px=xv;row.y_px=yv;row.manually_checked=check.checked;drawScan();scheduleMeasure(scan.view)}};x.addEventListener('input',apply);y.addEventListener('input',apply);check.addEventListener('change',apply);return el('tr',{},el('td',{text:pointLabel(row.landmark)}),el('td',{},x),el('td',{},y),el('td',{class:'value',text:Math.min(row.visibility,row.presence).toFixed(2)}),el('td',{},check))}))}
function renderComposition(){const box=$('composition-body'),e=scanUI.estimate;if(scanUI.estimateError){box.replaceChildren(el('p',{class:'status error',text:scanUI.estimateError}));return}if(!e){box.replaceChildren(el('p',{class:'note',text:'Loading…'}));return}const bf=e.body_fat_percent;const pending=Object.values(e.estimates).filter(x=>x.value==null&&x.unit==='%').map(x=>x.label+': '+x.status);const hero=el('div',{class:'fat-hero'},el('div',{class:'big',text:bf==null?'—':'≈ '+bf.toFixed(0)+'%'}),el('div',{},el('div',{class:'k',text:bf==null?'Body-fat estimate not available yet':'Estimated body fat'}),el('div',{class:'note',text:bf==null?(pending[0]||'Add the measurements listed below.'):(e.body_fat_range?'The equations give '+e.body_fat_range[0].toFixed(1)+'% to '+e.body_fat_range[1].toFixed(1)+'%. ':'')+'A rough estimate: see the notes below.'})));const pill=method=>method?el('span',{class:'pill'+(method==='tape'?' ok':''),text:method}):'—';const estimates=Object.values(e.estimates).map(x=>el('tr',{},el('td',{text:x.label}),el('td',{class:'value',text:x.value==null?'—':x.unit==='%'?x.value.toFixed(1)+'%':x.value.toFixed(2)}),el('td',{},pill(x.method)),el('td',{class:'wrap',text:x.status})));const front=(state.body_scan.front||{}).widths_cm||{},side=(state.body_scan.side||{}).depths_cm||{};const levels=LEVELS.map(level=>{const c=e.circumferences_cm[level];return el('tr',{},el('td',{text:BODY.levels[level]}),el('td',{class:'value',text:fmtLen(front[level])}),el('td',{class:'value',text:fmtLen(side[level])}),el('td',{class:'value',text:fmtLen(c.value)}),el('td',{},pill(c.method)))});box.replaceChildren(hero,table(['Equation','Result','From','Status'],estimates),table(['Level','Front width','Side depth','Circumference','From'],levels),el('ul',{class:'notes'},...e.notes.map(n=>el('li',{text:n}))))}
function fillBodyInputs(){$('unit-select').value=scanUI.unit;const height=state.body_scan.height_cm,input=$('height-input');input.value=height==null?'':String(+toUnit(height).toFixed(1));input.classList.remove('invalid');input.placeholder=scanUI.unit==='cm'?'For example, 170':'For example, 67';$('height-label').textContent='Your height ('+scanUI.unit+')';$('formula-sex').value=state.body_scan.formula_sex||'';for(const level of LEVELS){const v=state.body_scan.tape_cm[level],tape=$('tape-'+level);tape.value=v==null?'':String(+toUnit(v).toFixed(1));tape.classList.remove('invalid');$('tape-label-'+level).textContent=BODY.levels[level]+' ('+scanUI.unit+')'}}
function readLength(input,low,high){if(input.value==='')return{value:null,ok:true};const cm=fromUnit(Number(input.value));const ok=Number.isFinite(cm)&&cm>=low&&cm<=high;return{value:ok?Math.round(cm*10)/10:null,ok}}
function buildBodyControls(){$('guide-controls').replaceChildren(...LEVELS.map((level,index)=>{const input=el('input',{type:'range',min:'0',max:'100',step:'1',id:'guide-'+level});const out=el('output',{id:'guide-'+level+'-out'});input.addEventListener('input',()=>{const scan=currentScan();if(!scan)return;scan.guides[level]=Number(input.value);out.textContent='y '+input.value;drawScan();scheduleMeasure(scanUI.view)});return el('div',{class:'guide-row'},el('label',{for:'guide-'+level},el('span',{class:'sw',style:'background:'+LEVEL_COLORS[level]}),(index+1)+' · '+BODY.levels[level]),input,out)}));$('tape-inputs').replaceChildren(...LEVELS.map(level=>{const input=el('input',{type:'number',id:'tape-'+level,min:'0',step:'0.5',inputmode:'decimal',placeholder:'Optional'});input.addEventListener('input',()=>{const {value,ok}=readLength(input,10,300);input.classList.toggle('invalid',!ok);state.body_scan.tape_cm[level]=value;update();scheduleEstimate()});return el('div',{class:'field'},el('label',{class:'field-label',for:'tape-'+level,id:'tape-label-'+level}),input)}))}
function forgetScan(scan){if(scan)api('/api/body/forget',{scan_id:scan.scan_id}).catch(()=>{})}
function resetScans(){for(const view of VIEWS){forgetScan(scanUI.scans[view]);scanUI.scans[view]=null}buildPointTable();renderReview();scanMessage('')}
async function analyzeBlob(blob,source){if(scanUI.busy)return;const view=scanUI.view;if(blob.size>20*1024*1024){scanMessage('Choose a photo smaller than 20 MB.',true);return}scanUI.busy=true;setScanButtons();scanMessage('Locating body points and tracing the outline… The first scan also loads the pose model.');try{const r=await api('/api/body/analyze?view='+view+'&source='+source,blob,blob.type&&blob.type.startsWith('image/')?blob.type:'image/jpeg');const scan={...r,guides:{...r.defaults.guides},head_y:r.defaults.head_y,sole_y:r.defaults.sole_y,confirmed:false,result:null,seq:0};scan.img=await loadImage(r.image);scan.maskImg=r.mask?await loadImage(r.mask):null;forgetScan(scanUI.scans[view]);scanUI.scans[view]=scan;if(scanUI.view===view)buildPointTable();renderReview();await remeasure(view);const tips=view==='front'?'Front view scanned. Check the guides, confirm the height lines, then add a side view.':'Side view scanned. Check the guides and confirm the height lines.';scanMessage([tips,...r.defaults.notes].join(' '));if(scanUI.view===view)$('review-card').scrollIntoView({behavior:'smooth',block:'start'})}catch(error){scanMessage(error.message,true)}finally{scanUI.busy=false;setScanButtons()}}
function setScanButtons(){const off=!scanUI.available||scanUI.busy;$('photo-button').disabled=off;$('camera-start').disabled=!scanUI.available||cam.running;$('camera-stop').disabled=!cam.running;$('camera-capture').disabled=off||!cam.running||cam.counting}
function setView(view){if(cam.counting||scanUI.busy)return;scanUI.view=view;scanMessage('');document.querySelectorAll('[data-view]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.view===view)));$('view-tip').textContent=VIEW_TIPS[view];buildPointTable();renderReview()}
function setSource(source){scanUI.source=source;document.querySelectorAll('[data-source]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.source===source)));$('photo-pane').hidden=source!=='photo';$('camera-pane').hidden=source!=='camera';if(source!=='camera')stopCamera()}
function camMessage(text){$('camera-msg').textContent=text;$('camera-msg').hidden=!text}
async function startCamera(){if(cam.running)return;if(!window.isSecureContext||!navigator.mediaDevices||!navigator.mediaDevices.getUserMedia){$('camera-empty').textContent='This browser can only use the camera on the app’s local address, such as http://127.0.0.1:8765.';return}try{$('camera-empty').textContent='Requesting camera access…';cam.stream=await navigator.mediaDevices.getUserMedia({video:{width:{ideal:1280},height:{ideal:720},facingMode:'user'},audio:false});const video=$('camera-video');video.srcObject=cam.stream;video.hidden=false;await video.play();$('camera-empty').hidden=true;cam.running=true;camMessage('Step back until your whole body, head to feet, is in view.');setScanButtons();liveTick()}catch(error){stopCamera();$('camera-empty').textContent=error&&error.name==='NotAllowedError'?'Camera permission was blocked. Allow camera access for this page in the browser’s address bar, then try again.':error&&error.name==='NotFoundError'?'No camera was found. Connect a camera or upload a photo instead.':'Could not start the camera: '+(error&&error.message||error)}}
function stopCamera(){cam.running=false;clearTimeout(cam.loop);if(cam.stream)cam.stream.getTracks().forEach(track=>track.stop());cam.stream=null;const video=$('camera-video');video.srcObject=null;video.hidden=true;const overlay=$('camera-overlay');overlay.getContext('2d').clearRect(0,0,overlay.width,overlay.height);$('camera-empty').hidden=false;$('camera-empty').textContent='Camera is off. Start the camera, then step back until your whole body is in view.';camMessage('');$('live-metrics').replaceChildren();setScanButtons()}
function frameBlob(maxEdge,quality){const video=$('camera-video'),w=video.videoWidth,h=video.videoHeight;if(!w||!h)return Promise.resolve(null);const scale=Math.min(1,maxEdge/Math.max(w,h)),canvas=document.createElement('canvas');canvas.width=Math.round(w*scale);canvas.height=Math.round(h*scale);canvas.getContext('2d').drawImage(video,0,0,canvas.width,canvas.height);return new Promise(resolve=>canvas.toBlob(resolve,'image/jpeg',quality))}
async function liveTick(){if(!cam.running)return;if(!cam.busy&&!document.hidden&&!scanUI.busy){cam.busy=true;try{const blob=await frameBlob(640,.75);if(blob&&cam.running){const r=await api('/api/body/live?threshold='+scanUI.threshold,blob,'image/jpeg');if(cam.running){drawLive(r);if(!cam.counting)camMessage(r.message==='Tracking one person'?'Tracking you. Capture when your whole body is in view.':r.message)}}}catch(error){if(cam.running)camMessage(error.message)}finally{cam.busy=false}}cam.loop=setTimeout(liveTick,120)}
function drawLive(r){const overlay=$('camera-overlay'),ctx=overlay.getContext('2d');if(overlay.width!==r.width||overlay.height!==r.height){overlay.width=r.width;overlay.height=r.height}ctx.clearRect(0,0,overlay.width,overlay.height);if(r.rows.length)drawSkeleton(ctx,r.rows,row=>row.manually_checked||Math.min(row.visibility,row.presence)>=scanUI.threshold,Math.max(1.5,r.width/450));$('live-metrics').replaceChildren(...Object.entries(BODY.ratios).map(([key,label])=>el('div',{class:'metric'},el('div',{class:'k',text:label}),el('div',{class:'v',text:fmtRatio(r.ratios[key],3)}),el('div',{class:'s',text:r.ratios[key]==null?'Needs all points in view':'Live estimate'}))))}
async function capture(){if(!cam.running||cam.counting||scanUI.busy)return;cam.counting=true;setScanButtons();try{for(let s=Number($('camera-timer').value);s>0;s--){$('countdown').textContent=String(s);$('countdown').hidden=false;camMessage('Hold still in the '+scanUI.view+' view pose…');await sleep(1000);if(!cam.running)return}$('countdown').hidden=true;const blob=await frameBlob(1800,.92);if(!blob)throw Error('No camera frame is available yet.');camMessage('Captured. Measuring…');cam.counting=false;await analyzeBlob(blob,'camera');if(cam.running)camMessage(scanUI.view==='front'&&!scanUI.scans.side?'Front view captured. Choose “2 · Side view” above, turn 90°, and capture again.':'Captured. Review the result below.')}catch(error){scanMessage(error.message,true)}finally{cam.counting=false;$('countdown').hidden=true;setScanButtons()}}
async function exportScan(kind,filename){const scan=currentScan();if(!scan)return;try{download(filename,await api('/api/body/export',{...settingsFor(scan),kind}))}catch(error){scanMessage(error.message,true)}}
async function checkBody(){try{const r=await (await fetch('/api/body/status')).json();scanUI.available=!!r.available;if(!r.available){const box=$('body-unavailable');box.replaceChildren(el('strong',{text:'The body scanner is not set up on this computer. '}),document.createTextNode(r.message),el('code',{text:r.install}),document.createTextNode('Height, tape measurements and body-fat equations still work below.'));box.hidden=false}}catch(e){scanUI.available=false}setScanButtons()}
function initBody(){buildBodyControls();document.querySelectorAll('[data-view]').forEach(b=>b.addEventListener('click',()=>setView(b.dataset.view)));document.querySelectorAll('[data-source]').forEach(b=>b.addEventListener('click',()=>setSource(b.dataset.source)));document.querySelectorAll('[data-layer]').forEach(b=>b.addEventListener('click',()=>{const key=b.dataset.layer;scanUI.layers[key]=!scanUI.layers[key];b.setAttribute('aria-pressed',String(scanUI.layers[key]));drawScan()}));const input=$('photo-input');$('photo-button').addEventListener('click',()=>input.click());input.addEventListener('change',()=>{const file=input.files[0];input.value='';if(file)analyzeBlob(file,'photo')});const zone=$('dropzone');for(const type of ['dragenter','dragover'])zone.addEventListener(type,e=>{e.preventDefault();zone.classList.add('drag')});for(const type of ['dragleave','drop'])zone.addEventListener(type,e=>{e.preventDefault();zone.classList.remove('drag')});zone.addEventListener('drop',e=>{const file=e.dataTransfer.files[0];if(file&&scanUI.available)analyzeBlob(file,'photo')});for(const [id,key] of [['head-guide','head_y'],['sole-guide','sole_y']])$(id).addEventListener('input',()=>{const scan=currentScan();if(!scan)return;scan[key]=Number($(id).value);scan.confirmed=false;$('height-confirm').checked=false;syncHeightOutputs(scan);drawScan();scheduleMeasure(scanUI.view)});$('height-confirm').addEventListener('change',e=>{const scan=currentScan();if(!scan)return;scan.confirmed=e.target.checked;drawScan();scheduleMeasure(scanUI.view,0)});$('height-input').addEventListener('input',()=>{const input=$('height-input'),{value,ok}=readLength(input,50,250);input.classList.toggle('invalid',!ok);state.body_scan.height_cm=value;update();$('height-confirm').disabled=value==null;for(const view of VIEWS)if(scanUI.scans[view])scheduleMeasure(view);scheduleEstimate()});$('unit-select').addEventListener('change',()=>{scanUI.unit=$('unit-select').value==='in'?'in':'cm';try{localStorage.setItem('style-compass-unit',scanUI.unit)}catch(e){}fillBodyInputs();for(const view of VIEWS)if(scanUI.scans[view])scheduleMeasure(view,0);updateSlots();renderComposition()});$('formula-sex').addEventListener('change',()=>{state.body_scan.formula_sex=$('formula-sex').value;update();scheduleEstimate(0)});$('threshold').addEventListener('input',()=>{scanUI.threshold=Number($('threshold').value);$('threshold-out').textContent=scanUI.threshold.toFixed(2);for(const view of VIEWS)if(scanUI.scans[view])scheduleMeasure(view)});$('camera-start').addEventListener('click',startCamera);$('camera-stop').addEventListener('click',stopCamera);$('camera-capture').addEventListener('click',capture);$('dl-ratios').addEventListener('click',()=>exportScan('ratios_png','body_ratios_'+scanUI.view+'.png'));$('dl-outline').addEventListener('click',()=>exportScan('outline_png','body_outline_'+scanUI.view+'.png'));$('dl-scan-csv').addEventListener('click',()=>exportScan('scan_csv','body_scan_'+scanUI.view+'.csv'));$('remove-scan').addEventListener('click',()=>{const view=scanUI.view;forgetScan(scanUI.scans[view]);scanUI.scans[view]=null;state.body_scan[view]=null;update();buildPointTable();renderReview();scheduleEstimate(0);scanMessage('Removed the '+view+' view scan.')});document.addEventListener('visibilitychange',()=>{if(document.hidden&&cam.counting)return});$('view-tip').textContent=VIEW_TIPS.front;checkBody()}

document.querySelectorAll('[data-key]').forEach(el=>el.addEventListener(el.tagName==='SELECT'?'change':'input',()=>{const key=el.dataset.key;state[key]=el.type==='range'?Number(el.value):el.type==='number'?(el.value===''?null:Number(el.value)):el.value;update()}));
document.querySelectorAll('[data-flex]').forEach(el=>el.addEventListener('change',()=>{const key=el.dataset.flex;state.flexible_groups=el.checked?[...state.flexible_groups,key]:state.flexible_groups.filter(x=>x!==key);update()}));
document.querySelectorAll('[data-step]').forEach(el=>el.addEventListener('click',()=>showStep(Number(el.dataset.step))));$('back-button').addEventListener('click',()=>showStep(step-1));$('next-button').addEventListener('click',()=>showStep(step+1));
$('survey-form').addEventListener('submit',async event=>{event.preventDefault();const submit=$('submit-button');submit.disabled=true;submit.textContent='Creating profile…';try{showProfile(await completeSurvey(state))}catch(error){status(error.message,true);$('status').scrollIntoView({behavior:'smooth',block:'center'})}finally{submit.disabled=false;submit.textContent='Finish survey & save answers'}});
$('edit-button').addEventListener('click',()=>{$('survey-view').hidden=false;$('result-view').hidden=true;showStep(step)});
$('download-json').addEventListener('click',()=>{if(profile)download('style_profile.json',JSON.stringify(profile,null,2),'application/json')});
$('download-csv').addEventListener('click',()=>{if(profile){const m=profile.matrix;download('style_preference_matrix.csv',m.feature_names.join(',')+'\r\n'+m.values[0].join(',')+'\r\n','text/csv;charset=utf-8')}});
$('download-body-csv').addEventListener('click',async()=>{if(!profile)return;try{download('body_scan_summary.csv',await api('/api/body/export',{kind:'summary_csv',body_scan:profile.preferences.body_scan}))}catch(error){status(error.message,true)}});
$('reset-button').addEventListener('click',()=>{if(!window.confirm('Clear this draft and start a new survey?'))return;invalidateCompletedSurvey();try{sessionStorage.removeItem('style-compass-draft-v5')}catch(e){}stopCamera();resetScans();state=clone(CONFIG.defaults);profile=null;$('survey-view').hidden=false;$('result-view').hidden=true;populate();showStep(0);scheduleEstimate(0);status('Started a fresh survey.')});
$('import-button').addEventListener('click',()=>$('import-file').click());$('import-file').addEventListener('change',async event=>{const file=event.target.files[0];if(!file)return;try{if(file.size>65536)throw Error('Choose a profile JSON file smaller than 64 KB.');const raw=JSON.parse(await file.text());if(raw.schema_version&&!['1.0','2.0','3.0','4.0'].includes(raw.schema_version))throw Error('This profile uses an unsupported version.');const result=await createProfile(raw.preferences||raw);stopCamera();resetScans();mergeState(result.preferences);profile=null;populate();$('survey-view').hidden=false;$('result-view').hidden=true;showStep(0);scheduleEstimate(0);status('Profile imported. You can edit any of your answers.')}catch(error){status(error.message||'Could not read this profile.',true)}finally{event.target.value=''}});
initBody();populate();showStep(0,false);renderReview();scheduleEstimate(0);
</script></body></html>'''


class RequestError(Exception):
    def __init__(self, status, message):
        super().__init__(message)
        self.status = status


class SurveyServer(ThreadingHTTPServer):
    daemon_threads = True

    def service_actions(self):
        store=globals().get('COMPLETED_SURVEYS')
        if store is not None:
            with store.lock:store._purge()
        super().service_actions()


def _handle_profile(data, query):
    return build_profile(data)


def _handle_analyze(raw, query):
    return analyze_upload(raw, query.get("view", ["front"])[0], query.get("source", ["photo"])[0])


def _handle_measure(data, query):
    if not isinstance(data, dict):
        raise SurveyError("Scan settings must be a JSON object.")
    scan = SCANS.get(data.get("scan_id"))
    return measure_scan(scan, scan_settings(data, scan))


def _handle_live(raw, query):
    try:
        threshold = float(query.get("threshold", ["0.6"])[0])
    except ValueError:
        threshold = 0.6
    threshold = min(0.95, max(0.2, threshold)) if math.isfinite(threshold) else 0.6
    return analyze_live_frame(raw, threshold)


def _handle_estimate(data, query):
    return estimate_body(data)


def _handle_forget(data, query):
    if isinstance(data, dict):
        SCANS.forget(data.get("scan_id"))
    return {"status": "ok"}


def _handle_export(data, query):
    if not isinstance(data, dict):
        raise SurveyError("The download request must be a JSON object.")
    kind = data.get("kind")
    if kind == "summary_csv":
        if set(data) - {"kind", "body_scan"}:
            raise SurveyError("The download request contains unrecognized fields.")
        return RawResponse(body_summary_csv(data.get("body_scan")).encode("utf-8"), "text/csv; charset=utf-8")
    scan = SCANS.get(data.get("scan_id"))
    body, content_type = export_scan(scan, scan_settings(data, scan), kind)
    return RawResponse(body, content_type)


class RawResponse:
    def __init__(self, body, content_type):
        self.body, self.content_type = body, content_type


# path: (body kind, size limit, needs the scanner packages, handler)
POST_ROUTES = {
    "/api/profile": ("json", 32768, False, _handle_profile),
    "/api/body/estimate": ("json", 32768, False, _handle_estimate),
    "/api/body/analyze": ("image", MAX_UPLOAD_BYTES, True, _handle_analyze),
    "/api/body/live": ("image", MAX_LIVE_BYTES, True, _handle_live),
    "/api/body/measure": ("json", 65536, True, _handle_measure),
    "/api/body/export": ("json", 65536, False, _handle_export),
    "/api/body/forget": ("json", 4096, False, _handle_forget),
}


class SurveyHandler(BaseHTTPRequestHandler):
    server_version = "StyleCompass/2.0"

    def log_message(self, fmt, *args):
        # Never log survey bodies, photos or measurement values.
        pass

    def send_body(self, status, body, content_type):
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.end_headers()
        self.wfile.write(body)

    def send_json(self, status, value):
        self.send_body(status, json.dumps(value, ensure_ascii=False, allow_nan=False), "application/json; charset=utf-8")

    def do_GET(self):
        path = urlsplit(self.path).path
        if path == "/":
            self.send_body(200, APP_HTML.replace("__APP_CONFIG__", json.dumps(public_config())), "text/html; charset=utf-8")
        elif path == "/api/health":
            self.send_json(200, {"status": "ok", "app": "Style Compass", "schema_version": SCHEMA_VERSION})
        elif path == "/api/body/status":
            self.send_json(200, body_status())
        elif path == "/favicon.ico":
            self.send_body(204, b"", "image/x-icon")
        else:
            self.send_json(404, {"error": "Page not found."})

    def _read(self, limit):
        try:
            length = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            raise RequestError(400, "Invalid request length.")
        if not 0 < length <= limit:
            size = f"{limit // (1024 * 1024)} MB" if limit >= 1024 * 1024 else f"{limit // 1024} KB"
            raise RequestError(413, f"The upload must be smaller than {size}.")
        return self.rfile.read(length)

    def do_POST(self):
        parts = urlsplit(self.path)
        route = POST_ROUTES.get(parts.path)
        if route is None:
            self.send_json(404, {"error": "Endpoint not found."})
            return
        origin = self.headers.get("Origin")
        if origin and urlsplit(origin).netloc != self.headers.get("Host"):
            self.send_json(403, {"error": "Open the survey from its local app address."})
            return
        kind, limit, needs_scanner, handler = route
        content_type = self.headers.get("Content-Type", "").split(";")[0].strip().lower()
        if kind == "json" and content_type != "application/json":
            self.send_json(415, {"error": "Please submit the survey as JSON."})
            return
        if kind == "image" and not content_type.startswith("image/"):
            self.send_json(415, {"error": "Please upload a JPG, PNG or WebP image."})
            return
        if needs_scanner and not body_status()["available"]:
            status = body_status()
            self.send_json(503, {"error": f"{status['message']} {status['install']}"})
            return
        try:
            raw = self._read(limit)
            data = json.loads(raw.decode("utf-8")) if kind == "json" else raw
            result = handler(data, parse_qs(parts.query))
        except RequestError as error:
            self.send_json(error.status, {"error": str(error)})
        except (UnicodeDecodeError, json.JSONDecodeError):
            self.send_json(400, {"error": "Please submit valid JSON."})
        except ValueError as error:  # SurveyError and readable photo/detection problems.
            self.send_json(400, {"error": str(error)})
        except RuntimeError as error:  # Missing packages or model.
            self.send_json(503, {"error": str(error)})
        except Exception as error:  # Keep the server alive and the message readable.
            self.send_json(500, {"error": f"The request failed unexpectedly ({type(error).__name__}). Please try again."})
        else:
            if isinstance(result, RawResponse):
                self.send_body(200, result.body, result.content_type)
            else:
                self.send_json(200, result)



# All interface assets are inline to keep one full Python file.
STUDIO_HTML = r'''
<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Style Compass · MATLAB outfit selector</title>
<style>
:root{--ink:#1d2b46;--muted:#68758b;--blue:#3946a3;--line:#dce3ed;--bg:#f3f5fa}*{box-sizing:border-box}body{margin:0;font:16px/1.5 system-ui,-apple-system,"Segoe UI",sans-serif;background:var(--bg);color:var(--ink)}button,input,select{font:inherit}button,a{touch-action:manipulation}button{cursor:pointer}a{color:var(--blue)}button:focus-visible,a:focus-visible,input:focus-visible,select:focus-visible{outline:3px solid #8c9ae0;outline-offset:3px}[hidden]{display:none!important}header{background:white;border-bottom:1px solid var(--line);padding:22px max(25px,calc((100vw - 1240px)/2));display:flex;align-items:center;gap:24px}header strong{font-size:18px;letter-spacing:.06em}nav{margin-left:auto;display:flex;gap:18px;align-items:center}.button,button{border:1px solid var(--line);border-radius:9px;padding:10px 15px;color:var(--ink);background:white;text-decoration:none;font-weight:600;font-size:14px}.primary{background:var(--blue);border-color:var(--blue);color:white}.quiet{padding:7px 11px;font-size:13px}button:disabled{opacity:.45;cursor:default}.wrap{max-width:1240px;margin:35px auto;padding:0 25px}h1{font-size:38px;line-height:1.15;letter-spacing:-.04em;margin:0 0 12px}h2{font-size:23px;margin:0 0 10px}h3,p{margin:0}.muted,.small{color:var(--muted)}.small{font-size:14px}.eyebrow{font-size:12px;letter-spacing:.12em;font-weight:800;color:var(--blue);margin-bottom:8px}.panel{border:1px solid var(--line);border-radius:16px;background:white;padding:24px;margin-bottom:22px}.hero{display:flex;justify-content:space-between;align-items:start;gap:25px}.badge{font-size:13px;font-weight:700;background:#e9edff;color:var(--blue);border-radius:9px;padding:9px 13px;white-space:nowrap}.profile{display:flex;gap:10px;flex-wrap:wrap;margin-top:18px}.pill{background:#eef1f7;color:#475772;border-radius:7px;padding:5px 9px;font-size:13px}.steps{display:grid;grid-template-columns:repeat(2,1fr);gap:16px;margin-top:25px}.step{border:1px solid var(--line);border-radius:14px;background:white;padding:21px;display:flex;flex-direction:column;gap:12px}.step button{margin-top:auto}.step h2{font-size:19px}.step p{font-size:14px;color:var(--muted)}pre{white-space:pre-wrap;overflow-wrap:anywhere;background:#eff2f8;border-radius:8px;padding:12px;font-size:12px;line-height:1.6;margin:0}.controls{display:grid;grid-template-columns:1.4fr 1.4fr 1fr 1fr;gap:18px;align-items:end;margin-top:24px}.field{display:flex;flex-direction:column;gap:6px}.field label{font-size:14px;font-weight:650}select{padding:9px;border:1px solid var(--line);border-radius:8px;background:white;color:var(--ink);width:100%}.check{font-size:14px;display:flex;gap:7px;align-items:center;min-height:42px}.check input{accent-color:var(--blue)}.notice{padding:14px 18px;margin:20px 0;border-radius:10px;background:#eaf3ef;color:#25614c}.notice.error{background:#fff0e9;color:#8d3f29}.waiting{text-align:center;padding:42px 25px;border:1px dashed #b8c3d6;border-radius:15px;margin-top:26px}.waiting p{max-width:620px;margin:10px auto;color:var(--muted)}.look-head,.actions{display:flex;align-items:center;justify-content:space-between;gap:15px}.score{font-size:36px;letter-spacing:-.04em;font-weight:750;color:var(--blue);text-align:right;line-height:1.2}.score small{display:block;font-size:12px;color:var(--muted);font-weight:500;letter-spacing:0}.cards{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:20px;margin:20px 0}.piece{min-width:0;touch-action:pan-y;user-select:none}.piece-top{display:flex;justify-content:space-between;align-items:center;margin-bottom:9px;font-size:13px;font-weight:700;text-transform:uppercase;letter-spacing:.03em}.piece-top button{font-size:12px;padding:5px 9px;text-transform:none;letter-spacing:0}.locked{background:#e8edff;border-color:#7d8ec9;color:var(--blue)}.piece img{width:100%;height:280px;object-fit:contain;background:#f7f8fb;border:1px solid #edf0f6;border-radius:11px;-webkit-user-drag:none}.piece .name{font-size:14px;font-weight:650;min-height:44px;margin:9px 0 3px}.piece .buttons{display:flex;justify-content:space-between;gap:6px;margin-top:10px}.piece .buttons button{font-size:13px;padding:7px 10px}.actions{flex-wrap:wrap}.actions>div{display:flex;gap:10px;flex-wrap:wrap}.explanation{display:grid;grid-template-columns:repeat(3,1fr);gap:10px;margin-top:15px}.group{display:flex;justify-content:space-between;background:#f3f5f9;padding:9px;border-radius:7px;font-size:13px}.saved{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:15px;margin-top:18px}.saved article{padding:15px;border:1px solid var(--line);border-radius:12px}.saved .images{display:flex;height:130px;gap:5px}.saved img{width:30%;object-fit:contain;background:#f7f8fb}.saved select{margin-top:10px}.foot{font-size:13px;color:var(--muted);margin:28px 0}dialog{border:1px solid var(--line);border-radius:16px;width:min(900px,94vw);max-height:90vh;padding:25px}dialog::backdrop{background:#17244380}.picker{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:12px;margin-top:18px}.picker button{padding:9px;text-align:left;font-size:12px;font-weight:500}.picker img{height:170px;width:100%;object-fit:contain}
@media(max-width:900px){header{padding:18px 24px;flex-wrap:wrap;gap:12px}nav{gap:10px}.steps{grid-template-columns:1fr}.controls{grid-template-columns:1fr 1fr}.hero{display:block}.badge{display:inline-block;margin-top:15px}.cards{gap:12px}.piece img{height:220px}.explanation{grid-template-columns:1fr 1fr}.saved{grid-template-columns:1fr 1fr}}
@media(max-width:600px){h1{font-size:30px}.wrap{padding:0 15px;margin-top:24px}header strong{font-size:15px}nav{margin-left:0}.panel{padding:18px}.cards{grid-template-columns:1fr}.piece{display:grid;grid-template-columns:120px 1fr;column-gap:15px}.piece-top{grid-column:1/-1}.piece img{height:170px;grid-row:2/5}.piece .name{min-height:0}.piece .buttons{flex-wrap:wrap}.piece .buttons button{font-size:12px;padding:7px}.explanation,.saved{grid-template-columns:1fr}.picker{grid-template-columns:1fr 1fr}.actions{align-items:stretch}.actions>div{width:100%}.score{font-size:30px}}
</style></head><body>
<header><strong>STYLE COMPASS</strong><span class="small">Python survey · MATLAB processor</span><nav><a href="/survey" class="button">Survey & body scan</a><a href="/help">Setup & instructions</a></nav></header>
<main class="wrap"><section class="hero"><div><div class="eyebrow">A SIMPLER OUTFIT SELECTOR</div><h1>Your preferences. MATLAB’s calculations.</h1><p class="muted">Complete the survey, process it in MATLAB, then explore the selected clothes.</p><div id="profile-summary" class="profile"></div></div><span class="badge" id="processor">Survey not completed</span></section>
<div id="notice" class="notice" role="status" hidden></div>
<section id="matlab-workflow" class="steps" aria-label="Completed survey actions" hidden><article class="step"><div class="eyebrow">1 · EXPORT</div><h2>Use your completed survey.</h2><p>Only the answers you finished and saved are used. The request includes those targets, the clothing catalog and the MATLAB function.</p><button class="primary" id="export">Download saved survey for MATLAB</button></article><article class="step"><div class="eyebrow">2 · PROCESS</div><h2>Run the clothing calculation.</h2><p>Upload the request ZIP to MATLAB Online, unzip it, open that folder, and run:</p><pre>select_clothes("request.json", "clothing_catalog.csv", "matlab_results.json")</pre><a href="https://matlab.mathworks.com/" target="_blank" rel="noopener">Open MATLAB Online</a></article></section>
<section class="panel" style="margin-top:24px"><h2>Import MATLAB outfits</h2><p class="small">Already have matlab_results.json? Import it even after changing your survey or restarting the app. Scores describe the answers originally sent to MATLAB.</p><button class="primary" id="import" style="margin-top:12px">Import MATLAB results</button><input id="result-file" type="file" accept=".json,application/json" hidden></section>
<section id="outfit-options" class="controls" aria-label="Outfit options" hidden><div class="field"><label for="gender">Catalog styles</label><select id="gender"><option>All adults</option><option>Men</option><option>Women</option><option>Unisex</option><option>Boys</option><option>Girls</option></select></div><div class="field"><label for="mode">Outfit format</label><select id="mode"><option value="separates">Top, bottoms & shoes</option><option value="onepiece">One-piece & shoes</option></select></div><label class="check"><input id="layer" type="checkbox">Include a layer</label><label class="check"><input id="accessory" type="checkbox">Include an accessory</label></section>
<div id="waiting" class="waiting"><h2 id="waiting-title">Complete your survey first.</h2><p id="waiting-description">Your answers will be stored temporarily when you finish. Nothing is exported from default or previously saved preferences.</p><a href="/survey" class="button">Complete or review my survey</a></div><section id="temporary-summary" class="panel" hidden style="margin-top:24px"><div class="look-head"><div><h2>Your saved survey answers</h2><p id="expires" class="small"></p></div><button id="clear-survey">Clear saved survey</button></div><div id="saved-answers" class="explanation"></div></section>
<section id="outfits" hidden style="margin-top:26px"><div class="panel" id="look-stage" tabindex="0" aria-label="MATLAB outfit; swipe background to change looks"><div class="look-head"><div><div class="eyebrow">SELECTED WITH MATLAB</div><h2 id="occasion"></h2><p class="small" id="look-count"></p></div><div class="score"><span id="score">—</span><small id="score-label">MATLAB preference score / 100</small></div></div><div id="cards" class="cards"></div><p class="small" id="look-note"></p><div class="actions" style="margin-top:18px"><div><button id="previous">Previous look</button><button id="next">Next look</button><button id="unlock">Unlock all</button></div><div><button id="save" class="primary">Save this look</button><button id="board">Download board</button></div></div><details style="margin-top:20px"><summary>Inspect MATLAB’s category scores</summary><div id="breakdown" class="explanation"></div></details></div></section>
<section class="panel" style="margin-top:24px"><div class="look-head"><div><h2>Saved looks <span id="saved-count">0</span></h2><p class="small">Saved in this browser. Rate combinations to record your preferences.</p></div><button id="saved-download">Download saved looks</button></div><div id="saved" class="saved"></div><button id="ratings" style="margin-top:18px">Export ratings CSV</button></section>
<p class="foot" id="catalog-note">Loading catalog…</p><p class="foot">Catalog traits are rubric estimates. Photos may include models; focus crops are approximate. Exact garment sizes and body-specific fit are unknown. Survey features, including optional body scans, remain available.</p></main>
<dialog id="picker"><div class="look-head"><h2 id="picker-title">Choose a piece</h2><button id="close-picker">Close</button></div><div class="picker" id="picker-grid"></div></dialog>
<script>
'use strict';
const $=id=>document.getElementById(id),copy=v=>JSON.parse(JSON.stringify(v));
const SURVEY_KEY='style-compass-completed-survey-v5',SAVED_KEY='style-compass-matlab-saved-v4';
const slots={top:'Top',bottom:'Bottoms',onepiece:'One-piece',shoes:'Shoes',outerwear:'Layer',accessory:'Accessory'};
const groupKeys=['era','weather','size','proportion','color','formality','texture','structure','coverage'];
let surveyToken=null,profile=null,options={gender:'All adults',mode:'separates',layer:false,accessory:false,locked:{},seed:0},result=null,current=null,index=0,lockChanged=false,saved=[];
function el(tag,text='',cls=''){const n=document.createElement(tag);n.textContent=text;if(cls)n.className=cls;return n}
function button(text,fn,cls=''){const b=el('button',text,cls);b.type='button';b.addEventListener('click',fn);return b}
function notice(text,error=false){$('notice').textContent=text;$('notice').className='notice'+(error?' error':'');$('notice').hidden=!text}
async function api(path,data){const r=await fetch(path,data?{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(data)}:{});const v=await r.json();if(!r.ok)throw Error(v.error||'The request failed.');return v}
function download(name,data,type='application/json'){const b=data instanceof Blob?data:new Blob([data],{type});const url=URL.createObjectURL(b);const a=el('a');a.href=url;a.download=name;a.click();setTimeout(()=>URL.revokeObjectURL(url),30000)}
function product(id){for(const p of Object.values(result?.choices||{}).flat()){if(p.id===Number(id))return p}return null}
function image(item){const n=el('img');n.src=item.image+'?focus=1';n.alt=item.name;n.loading='lazy';n.draggable=false;return n}
function profileSummary(){const p=profile.preferences;$('profile-summary').replaceChildren(...[p.occasion,p.weather+' weather','Formality '+p.formality+'/10','51 numerical preferences'].map(t=>el('span',t,'pill')))}
function swipe(node,fn){let start=null,suppress=0;node.addEventListener('click',e=>{if(Date.now()<suppress){e.preventDefault();e.stopImmediatePropagation()}},true);node.addEventListener('pointerdown',e=>{if(e.target.closest('button,select,input,a')||(node.id==='look-stage'&&e.target.closest('.piece')))return;start=[e.clientX,e.clientY]});node.addEventListener('pointerup',e=>{if(!start)return;const dx=e.clientX-start[0],dy=e.clientY-start[1];start=null;if(Math.abs(dx)>65&&Math.abs(dx)>Math.abs(dy)*1.4){e.stopPropagation();suppress=Date.now()+500;fn(dx<0?1:-1)}});node.addEventListener('pointercancel',()=>start=null)}
function render(){if(!result||!current)return;$('waiting').hidden=true;$('outfits').hidden=false;$('processor').textContent='MATLAB results imported';$('occasion').textContent='Imported MATLAB outfits';$('look-count').textContent=(index<0?'Your chosen combination':`Look ${index+1} of ${result.looks.length}`)+` · ${result.candidate_count} combinations computed in MATLAB`;$('score').textContent=current.score==null||current.evidence===0?'—':current.score.toFixed(1);$('score-label').textContent=current.score==null?'New combination: MATLAB score required':'Original MATLAB request score / 100';$('look-note').textContent=lockChanged?'Locks changed. Export another request to make MATLAB apply them.':current.score==null?'You combined pieces from MATLAB’s recommendations. Export another request to compute a score for this exact combination.':'Swipe a piece to switch it, or swipe the background to browse MATLAB’s computed combinations.';
 $('cards').replaceChildren(...Object.entries(current.items).map(([slot,id])=>{const item=product(id),card=el('article','','piece');card.tabIndex=0;const head=el('div','','piece-top'),locked=slot in options.locked;head.append(el('span',slots[slot]),button(locked?'Locked':'Lock',()=>{if(locked)delete options.locked[slot];else options.locked[slot]=id;lockChanged=true;render()},locked?'locked':''));const controls=el('div','','buttons');controls.append(button('Previous',()=>cycle(slot,-1)),button('Choose',()=>chooseDialog(slot)),button('Next',()=>cycle(slot,1)));card.append(head,image(item),el('p',item.name,'name'),el('p',item.color+' · '+item.type,'small'),controls);swipe(card,d=>cycle(slot,d));card.addEventListener('keydown',e=>{if(e.target===card&&['ArrowLeft','ArrowRight'].includes(e.key)){e.preventDefault();cycle(slot,e.key==='ArrowRight'?1:-1)}});return card}));
 $('breakdown').replaceChildren(...result.group_labels.map((label,i)=>{const known=current.group_evidence?.[i]>0;const row=el('div','','group');row.append(el('span',label),el('strong',known?Math.round(100*(1-Math.sqrt(current.group_distances[i]))).toString():'Unknown'));return row}));$('previous').disabled=$('next').disabled=lockChanged||result.looks.length<2;
}
function cycle(slot,d){const list=result.choices[slot];const i=list.findIndex(p=>p.id===current.items[slot]);selectPiece(slot,list[(i+d+list.length)%list.length].id)}
function selectPiece(slot,id){current=copy(current);current.items[slot]=id;if(slot in options.locked){options.locked[slot]=id;lockChanged=true}const match=result.looks.find(look=>Object.keys(look.items).every(s=>look.items[s]===current.items[s]));if(match){current=copy(match);index=result.looks.indexOf(match)}else{current.score=null;current.evidence=null;current.group_distances=null;current.group_evidence=null;index=-1}render()}
function chooseDialog(slot){$('picker-title').textContent='Choose '+slots[slot].toLowerCase();$('picker-grid').replaceChildren(...result.choices[slot].map(item=>{const b=button('',()=>{$('picker').close();selectPiece(slot,item.id)});b.append(image(item),el('p',item.name));return b}));$('picker').showModal()}
function navigate(d){if(!result||lockChanged)return;index=(Math.max(0,index)+d+result.looks.length)%result.looks.length;current=copy(result.looks[index]);render()}
function storeSaved(){try{localStorage.setItem(SAVED_KEY,JSON.stringify(saved))}catch(e){notice('Browser storage is full. Download saved looks to keep them.',true)}}
function renderSaved(){$('saved-count').textContent=saved.length;$('saved').replaceChildren(...saved.map(entry=>{const card=el('article'),imgs=el('div','','images');for(const item of entry.products.slice(0,3))imgs.append(image(item));const rating=el('select');rating.setAttribute('aria-label','Rate saved look '+entry.id);for(const [value,text] of [['','Not rated'],['1','1 · Dislike'],['2','2 · Fair'],['3','3 · Okay'],['4','4 · Like'],['5','5 · Love']]){const o=el('option',text);o.value=value;rating.append(o)}rating.value=entry.rating??'';rating.addEventListener('change',()=>{entry.rating=rating.value?Number(rating.value):null;storeSaved()});card.append(imgs,el('p',entry.occasion),el('p',entry.look.score==null?'Manual combination; not scored':'MATLAB score '+entry.look.score,'small'),rating,button('Remove',()=>{saved=saved.filter(v=>v.id!==entry.id);storeSaved();renderSaved()},'quiet'));return card}))}
for(const key of ['gender','mode','layer','accessory'])$(key).addEventListener('change',()=>{options[key]=$(key).type==='checkbox'?$(key).checked:$(key).value;options.locked={};result=current=null;lockChanged=false;$('outfits').hidden=true;$('waiting').hidden=false;$('processor').textContent='New MATLAB run required';notice('Options changed. Export a new request and run MATLAB to select clothes for these options.')});
$('export').addEventListener('click',async()=>{if(!profile||!surveyToken){notice('Finish your survey first.',true);return}const b=$('export');b.disabled=true;b.textContent='Preparing full catalog…';try{const r=await fetch('/api/matlab/request',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({survey_token:surveyToken,options})});if(!r.ok)throw Error((await r.json()).error);download('matlab_request.zip',await r.blob(),'application/zip');notice('Request exported. Run select_clothes in MATLAB Online, then import matlab_results.json. Python has not selected or scored any clothes.')}catch(e){notice(e.message,true)}finally{b.disabled=false;b.textContent='Download saved survey for MATLAB'}});
$('import').addEventListener('click',()=>$('result-file').click());$('result-file').addEventListener('change',async e=>{const file=e.target.files[0];if(!file)return;try{if(file.size>3*1024*1024)throw Error('Choose a result JSON smaller than 3 MB.');const imported=JSON.parse(await file.text());result=await api('/api/matlab/import',{result:imported});options=copy(result.options);for(const key of ['gender','mode','layer','accessory']){if($(key).type==='checkbox')$(key).checked=options[key];else $(key).value=options[key]}current=copy(result.looks[0]);index=0;lockChanged=false;render();notice(result.note)}catch(error){notice(error.message,true)}finally{e.target.value=''}});
$('previous').addEventListener('click',()=>navigate(-1));$('next').addEventListener('click',()=>navigate(1));swipe($('look-stage'),navigate);$('look-stage').addEventListener('keydown',e=>{if(e.target===$('look-stage')&&['ArrowLeft','ArrowRight'].includes(e.key)){e.preventDefault();navigate(e.key==='ArrowRight'?1:-1)}});$('unlock').addEventListener('click',()=>{options.locked={};lockChanged=true;render();notice('Locks cleared. Export another request to regenerate the recommendations in MATLAB.')});$('close-picker').addEventListener('click',()=>$('picker').close());
$('save').addEventListener('click',()=>{if(!current)return;if(saved.some(s=>JSON.stringify(s.look.items)===JSON.stringify(current.items))){notice('This look is already saved.');return}saved.push({id:crypto.randomUUID(),occasion:'Imported MATLAB outfits',look:copy(current),products:Object.values(current.items).map(id=>copy(product(id))),rating:null});storeSaved();renderSaved();notice('Look saved.')});$('saved-download').addEventListener('click',()=>download('saved_looks.json',JSON.stringify({saved_looks:saved},null,2)));
$('ratings').addEventListener('click',()=>{const entries=saved.filter(e=>e.rating!=null&&e.look.group_distances);if(!entries.length){notice('Rate a MATLAB-scored saved look first. Unscored manual combinations are excluded.');return}const rows=[['saved_id','rating',...groupKeys.map(k=>'g_'+k)],...entries.map(e=>[e.id,e.rating,...e.look.group_distances.map((d,i)=>e.look.group_evidence[i]>0?(1-Math.sqrt(d)).toFixed(6):'')])];download('outfit_ratings.csv',rows.map(r=>r.join(',')).join('\r\n')+'\r\n','text/csv')});
$('board').addEventListener('click',async()=>{try{const r=await fetch('/api/board',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({items:current.items})});if(!r.ok)throw Error((await r.json()).error);download('outfit_board.png',await r.blob(),'image/png')}catch(e){notice(e.message,true)}});
function showSavedSurvey(saved){
    profile=saved.profile;surveyToken=saved.survey_token;profileSummary();
    $('matlab-workflow').hidden=false;$('outfit-options').hidden=false;$('temporary-summary').hidden=false;
    $('processor').textContent='Completed survey saved';
    $('expires').textContent='Stored in this running app until '+new Date(saved.expires_at).toLocaleTimeString()+'. You can clear it sooner.';
    $('saved-answers').replaceChildren(...profile.summary.map(item=>{const row=el('div','','group');row.append(el('span',item.label),el('strong',item.value));return row}));
    $('waiting-title').textContent='Your completed answers are ready.';
    $('waiting-description').textContent='Any MATLAB request now uses this saved survey snapshot. Recommendations appear after MATLAB results are imported.';
    const delay=Math.max(0,new Date(saved.expires_at).getTime()-Date.now());
    setTimeout(()=>{clearSurveyDisplay(true);notice('Your temporary survey has expired. You can still import MATLAB results; complete the survey again to export new answers.')},Math.min(delay,2147483647));
}
function clearSurveyDisplay(keepResults=false){
    surveyToken=profile=null;if(!keepResults){result=current=null;lockChanged=false}
    try{sessionStorage.removeItem(SURVEY_KEY);sessionStorage.removeItem('style-compass-draft-v5')}catch(e){}
    $('matlab-workflow').hidden=true;$('outfit-options').hidden=true;$('temporary-summary').hidden=true;
    $('outfits').hidden=true;$('waiting').hidden=false;$('profile-summary').replaceChildren();
    $('processor').textContent='Survey not completed';$('waiting-title').textContent='Complete your survey first.';
    $('waiting-description').textContent='Finish the survey to temporarily save new answers, or import an existing MATLAB result above.';if(keepResults&&result&&current)render();
}
$('clear-survey').addEventListener('click',async()=>{const token=surveyToken;clearSurveyDisplay();if(token){try{await api('/api/survey/clear',{survey_token:token})}catch(e){notice('The browser reference was cleared, but the server could not be reached. Its copy expires automatically.',true);return}}notice('Your temporary survey answers were cleared.')});
async function boot(){
    try{
        const status=await api('/api/status');
        try{saved=JSON.parse(localStorage.getItem(SAVED_KEY)||'[]');if(!Array.isArray(saved))saved=[]}catch(e){saved=[]}
        renderSaved();
        $('catalog-note').textContent=status.catalog_count.toLocaleString()+' products are available. Survey answers must be completed and saved before a MATLAB request can be created.';
        for(const key of ['style-compass-profile-v3','style-compass-matlab-profile-v4','style-compass-draft-v1','style-compass-draft-v2','style-compass-draft-v4']){try{localStorage.removeItem(key)}catch(e){}}
        try{surveyToken=sessionStorage.getItem(SURVEY_KEY)}catch(e){}
        if(surveyToken){try{showSavedSurvey(await api('/api/survey/restore',{survey_token:surveyToken}))}catch(e){clearSurveyDisplay();notice(e.message,true)}}
    }catch(e){notice(e.message,true)}
}
boot();
</script></body></html>

'''

HELP_HTML = '<!doctype html><html><head><meta name="viewport" content="width=device-width,initial-scale=1"><title>Style Compass instructions</title><style>body{font:17px/1.65 system-ui;color:#20314b;max-width:900px;margin:40px auto;padding:0 25px;background:#f4f6fa}pre{white-space:pre-wrap;background:white;padding:18px;border-radius:10px}a{color:#3946a3}li{margin:10px 0}</style></head><body><a href="/">Back to app</a><h1>Three project files. MATLAB selects the clothes.</h1><p>Keep <b>outfit_app.py</b>, <b>select_clothes.m</b> and <b>clothing_database.zip</b> together. Do not unpack the database ZIP. Start with <code>python outfit_app.py</code>. The survey and basic studio need only Python\'s standard library.</p><ol><li>Complete the survey (including optional body scans if desired). All nine categories, priorities, flexible choices and profile exports are retained.</li><li>In the outfit studio, choose catalog style, separates/one-piece and optional layer/accessory. After finishing the survey, review the temporarily saved answers and download their MATLAB request ZIP.</li><li>Upload and unzip that request in MATLAB Online; set the extracted directory as Current Folder. It contains the COMPLETE numerical catalog, your numeric preference vector and the one MATLAB function.</li><li>Run the following commands. Download the generated result JSON, then import it in the Python app.</li></ol><pre>select_clothes("selftest")\nselect_clothes("request.json","clothing_catalog.csv","matlab_results.json")</pre><p>MATLAB filters the full catalog, scores garments, composes outfits and returns a ranked, varied shortlist. Python never supplies fallback clothing scores. To compute new recommendations for changed survey answers/options/locks, run MATLAB again. Existing result files can still be imported without matching the current survey; their scores describe the original request. Manual swaps choose only among MATLAB-returned products; a new combination has no computed score until MATLAB processes it.</p><p>Request ZIP and result JSON files are generated exchange data, not additional source files. Python cannot directly call MATLAB Online through the desktop Engine API, so this version uses mandatory manual file exchange. No desktop installation is required for that workflow.</p><h2>Optional body scanner and PNG exports</h2><p>Use Python 3.12 for these pinned optional packages:</p><pre>python -m pip install mediapipe==0.10.21 numpy==1.26.4 pillow==11.3.0</pre><p>The pose model is bundled inside the database archive and extracted to a temporary cache at startup. Camera/photo handling, editable guides, front/side measurements, height calibration, tape overrides and diagram/CSV exports are preserved. Raw photos are held in server memory; remove scans or stop the server to clear them. Completed survey answers are stored in process memory for up to one hour. Drafts and the reference to the completed survey use temporary tab storage. Saved looks are stored only when you explicitly save them.</p><h2>Data and assumptions</h2><p>The database contains a full or reduced selection of eligible products from Param Aggarwal\'s Fashion Product Images (Small), with their source images and explicit prototype numerical annotations. Garment dimensions and exact sizes are unavailable; body scans cannot guarantee clothing fit. Era data are sparse. Warmth, thickness, roughness, sheen, rigidity, proportion and coverage values are estimates. Color values are representative named-color prototypes. Photos can include models; focus crops are not background removal or virtual try-on.</p><p>Dataset source: <a href="https://www.kaggle.com/datasets/paramaggarwal/fashion-product-images-small">Fashion Product Images (Small)</a>. The database archive retains source provenance, the scoring rubric, quality report and third-party notices. MediaPipe is a Google pretrained model; no clothing-selection neural network is claimed.</p><h2>Validation</h2><p>Python integration, encoding and import validation are checked separately. MATLAB runtime is unavailable in the build environment: syntax checks and reference calculations do not replace actual MATLAB execution. Run the included MATLAB self-test and a real request in your MATLAB Online account.</p><p>Packages 2 (Simulink) and 3 (graphics) were not modified. Their earlier integration examples refer to the older architecture.</p></body></html>'

# ---------------------------------------------------------------------------
# MATLAB-only clothing application. This section does NOT score clothing.
# Earlier functions encode survey answers and preserve the optional scanner.
# ---------------------------------------------------------------------------
import hashlib
import shutil

ROOT=Path(__file__).resolve().parent
GROUP_KEYS=['era','weather','size','proportion','color','formality','texture','structure','coverage']
DATABASE=None
MODEL_CACHE_PATH=None


class ClothingDatabase:
    """One resource archive: CSV catalog, metadata, pictures and pose model."""
    def __init__(self,path=None):
        self.path=Path(path or ROOT/'clothing_database.zip')
        if not self.path.is_file():raise RuntimeError('Put clothing_database.zip beside outfit_app.py before starting.')
        self.archive=zipfile.ZipFile(self.path)
        self.manifest=json.loads(self.archive.read('manifest.json'))
        self.items={int(row['id']):row for row in csv.DictReader(io.StringIO(self.archive.read('products.csv').decode('utf-8')))}
        self.catalog_hash=self.manifest['catalog_sha256']
        self.names=self.manifest['feature_names']
        if self.names!=build_profile({})['matrix']['feature_names']:raise RuntimeError('Survey and database feature columns differ.')
        self.cache=tempfile.TemporaryDirectory(prefix='style_compass_')
        self.model=Path(self.cache.name)/MODEL_NAME
        # Extract a bundled DATA model, not another Python program.
        self.model.write_bytes(self.archive.read('pose_landmarker_full.task'))

    def public(self,identifier):
        identifier=valid_id(identifier)
        if identifier not in self.items:raise ValueError('Unknown product ID.')
        row=self.items[identifier]
        return {**row,'id':identifier,'image':'/image/'+str(identifier)+'.jpg'}

    def close(self):self.archive.close();self.cache.cleanup()


def valid_id(value):
    if isinstance(value,bool):raise ValueError('Product IDs must be integers.')
    try:number=float(value)
    except (TypeError,ValueError):raise ValueError('Product IDs must be integers.')
    if not math.isfinite(number) or number!=int(number):raise ValueError('Product IDs must be integers.')
    return int(number)


def normalize_options(raw):
    if not isinstance(raw,dict):raise ValueError('Options must be an object.')
    gender=_choice(raw.get('gender','All adults'),'catalog style',['All adults','Men','Women','Unisex','Boys','Girls'])
    mode=_choice(raw.get('mode','separates'),'outfit format',['separates','onepiece'])
    for key in ['layer','accessory']:
        if key in raw and not isinstance(raw[key],bool):raise ValueError('Optional pieces must be true or false.')
    locked=raw.get('locked',{})
    if not isinstance(locked,dict) or set(locked)-{'top','bottom','onepiece','shoes','outerwear','accessory'}:raise ValueError('Invalid locked pieces.')
    return {'gender':gender,'mode':mode,'layer':raw.get('layer',False),'accessory':raw.get('accessory',False),
            'locked':{slot:valid_id(value) for slot,value in locked.items()},
            'seed':int(_number(raw.get('seed',0),'combination seed',0,1000000,True))}


class CompletedSurveyStore:
    """Completed answers only: private in-memory snapshots, never default profiles.

    A random reference is held in this tab's sessionStorage. Answers expire one
    hour after completion and are lost when this Python process stops.
    """
    def __init__(self, ttl=3600, limit=128, clock=time.monotonic):
        self.ttl=ttl;self.limit=limit;self.clock=clock
        self.records=OrderedDict();self.lock=threading.RLock()

    def _purge(self):
        now=self.clock()
        for token in list(self.records):
            if self.records[token]['deadline']<=now:del self.records[token]

    def complete(self, preferences, previous_token=None):
        if not isinstance(preferences,dict) or not set(DEFAULTS).issubset(preferences):
            raise SurveyError('Complete and confirm the full survey before saving your answers.')
        profile=build_profile(preferences)
        token=secrets.token_urlsafe(32)
        record={'profile':profile,'revision':secrets.token_hex(16),
            'deadline':self.clock()+self.ttl,
            'expires_at':(datetime.now(timezone.utc)+timedelta(seconds=self.ttl)).isoformat()}
        with self.lock:
            self._purge()
            if isinstance(previous_token,str):self.records.pop(previous_token,None)
            self.records[token]=record
            while len(self.records)>self.limit:self.records.popitem(last=False)
        return {'survey_token':token,'profile':copy.deepcopy(profile),'expires_at':record['expires_at']}

    def get(self, token):
        if not isinstance(token,str) or not 20<=len(token)<=100:
            raise RequestError(409,'Finish the survey first. No completed answers have been saved for this tab.')
        with self.lock:
            self._purge();record=self.records.get(token)
            if record is None:
                raise RequestError(409,'Your temporary survey has expired or was cleared. Please finish the survey again.')
            return copy.deepcopy(record)

    def restore(self,token):
        record=self.get(token)
        return {'survey_token':token,'profile':record['profile'],'expires_at':record['expires_at']}

    def clear(self,token):
        with self.lock:
            self._purge()
            if isinstance(token,str):self.records.pop(token,None)


COMPLETED_SURVEYS=CompletedSurveyStore()


def prepare_request(data):
    """Export the exact completed server snapshot; ignore client-supplied profiles."""
    completed=COMPLETED_SURVEYS.get(data.get('survey_token'))
    profile=completed['profile']
    options=normalize_options(data.get('options',{}));m=profile['matrix']
    fingerprint={'preferences':profile['preferences'],'options':options,
        'catalog':DATABASE.catalog_hash,'survey_revision':completed['revision']}
    identifier=hashlib.sha256(json.dumps(fingerprint,sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()[:24]
    request={'schema_version':'4.0','job_id':identifier,'catalog_sha256':DATABASE.catalog_hash,
        'feature_names':m['feature_names'],'target':m['values'][0],'active':m['active_mask'],
        'group_ids':[GROUP_KEYS.index(key)+1 for key in m['groups']],
        'priority':[2.5 if key in profile['preferences']['priorities'] else 1 for key in GROUP_KEYS],
        'options':options,'profile':profile,
        'note':'These targets come from this completed survey snapshot. MATLAB must filter, score and select clothes from the full catalog.'}
    return request,profile


def request_archive(request):
    buffer=io.BytesIO()
    with zipfile.ZipFile(buffer,'w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('request.json',json.dumps(request,ensure_ascii=False,indent=2,allow_nan=False))
        z.writestr('clothing_catalog.csv',DATABASE.archive.read('clothing_catalog.csv'))
        z.write(ROOT/'select_clothes.m',arcname='select_clothes.m')
    return buffer.getvalue()


def validate_results(result,request=None):
    """Display standalone MATLAB results; never rescore against today's survey."""
    if not isinstance(result,dict) or result.get('schema_version')!='4.0' or result.get('processor')!='MATLAB':raise ValueError('Choose the result JSON generated by select_clothes.m.')
    # The original survey/session need not exist. Infer composition from MATLAB.
    slots=result.get('slots')
    allowed=['top','bottom','onepiece','shoes','outerwear','accessory']
    if (not isinstance(slots,list) or not slots or
        any(not isinstance(slot,str) or slot not in allowed for slot in slots) or
        len(set(slots))!=len(slots)):
        raise ValueError('Invalid MATLAB outfit slots.')
    base=['onepiece','shoes'] if 'onepiece' in slots else ['top','bottom','shoes']
    expected=base+([s for s in ['outerwear','accessory'] if s in slots])
    if slots!=expected:raise ValueError('MATLAB results must contain a complete outfit with shoes.')
    o=normalize_options({'mode':'onepiece' if 'onepiece' in slots else 'separates',
        'layer':'outerwear' in slots,'accessory':'accessory' in slots})
    job=result.get('job_id')
    if not isinstance(job,str) or not 1<=len(job)<=128:raise ValueError('Missing MATLAB result job ID.')
    catalog_changed=result.get('catalog_sha256')!=DATABASE.catalog_hash
    if not isinstance(result.get('choices'),dict) or set(result['choices'])!=set(slots):raise ValueError('Missing MATLAB product choices.')
    output_choices={};choice_ids={}
    for slot in slots:
        ids=result['choices'][slot]
        if isinstance(ids,(int,float)):ids=[ids]
        if not isinstance(ids,list) or not 1<=len(ids)<=24:raise ValueError('Invalid MATLAB choice list.')
        ids=[valid_id(value) for value in ids]
        if len(set(ids))!=len(ids):raise ValueError('Duplicate MATLAB product IDs.')
        for identifier in ids:
            if identifier not in DATABASE.items:
                raise ValueError('These MATLAB results include clothing missing from the current database. This can happen after switching to the smaller database. Export a new request with this database and run MATLAB again, or restore the database used originally.')
            product=DATABASE.public(identifier)
            try:DATABASE.archive.getinfo('images/'+str(identifier)+'.jpg')
            except KeyError:raise ValueError('A selected clothing photo is missing from the database. Restore the complete database ZIP.')
            if product['slot']!=slot:raise ValueError('A returned garment is in the wrong slot.')
        choice_ids[slot]=set(ids);output_choices[slot]=[DATABASE.public(identifier) for identifier in ids]
    looks=result.get('looks');looks=[looks] if isinstance(looks,dict) else looks
    if not isinstance(looks,list) or not 1<=len(looks)<=36:raise ValueError('MATLAB must return between 1 and 36 looks.')
    output_looks=[];seen=set()
    for look in looks:
        if not isinstance(look,dict) or not isinstance(look.get('items'),dict) or set(look['items'])!=set(slots):raise ValueError('Invalid MATLAB look.')
        items={slot:valid_id(look['items'][slot]) for slot in slots}
        for slot,identifier in items.items():
            if identifier not in choice_ids[slot]:raise ValueError('A look references a garment absent from MATLAB choices.')
        signature=tuple(items[slot] for slot in slots)
        if signature in seen:raise ValueError('Duplicate MATLAB outfit combinations.')
        seen.add(signature)
        numeric={}
        for key,high in [('score',100),('evidence',1)]:numeric[key]=_number(look.get(key),key,0,high)
        for key in ['group_distances','group_evidence']:
            row=look.get(key)
            if not isinstance(row,list) or len(row)!=9:raise ValueError('Expected nine group values.')
            numeric[key]=[_number(v,key,0,1) for v in row]
        output_looks.append({'id':str(look.get('id','look')),'items':items,**numeric})
    count=_number(result.get('candidate_count'),'candidate count',len(looks),512,True)
    return {'processor':'MATLAB','job_id':job,'profile':None,'options':o,'catalog_changed':catalog_changed,
        'slots':slots,'choices':output_choices,'looks':output_looks,'candidate_count':count,
        'group_labels':[GROUPS[key] for key in GROUP_KEYS],
        'note':'MATLAB outfits imported. Scores belong to the original MATLAB request, not your current survey.'+(' The database differs from the original, but all returned clothing IDs and photos are available.' if catalog_changed else '')}


def picture(identifier,focus=False):
    product=DATABASE.public(identifier);data=DATABASE.archive.read('images/'+str(product['id'])+'.jpg')
    if not focus or IMAGING_ERROR:return data
    with Image.open(io.BytesIO(data)) as source:
        image=source.convert('RGB');w,h=image.size;slot=product['slot']
        box=(.12,.20,.88,.76) if slot in ['top','outerwear'] else (.14,.16,.86,.96) if slot=='bottom' else (.08,.15,.92,.98) if slot=='onepiece' else (0,0,1,1)
        image=image.crop(tuple(round(v*(w if i%2==0 else h)) for i,v in enumerate(box)))
        out=io.BytesIO();image.save(out,'JPEG',quality=90);return out.getvalue()


def board(items):
    if IMAGING_ERROR:raise RuntimeError('Install NumPy and Pillow to export a picture board: python -m pip install numpy pillow')
    slots=[s for s in ['top','bottom','onepiece','shoes','outerwear','accessory'] if s in items]
    canvas=Image.new('RGB',(1200,160+420*math.ceil(len(slots)/3)),'#F4F6FA');draw=ImageDraw.Draw(canvas)
    draw.text((35,25),'STYLE COMPASS - Clothes selected with MATLAB',fill='#202C51',font=font(27,True))
    draw.text((35,72),'Product-photo collage. Sizes are unverified. Manual combinations have no new computed score.',fill='#657188',font=font(17))
    for j,slot in enumerate(slots):
        item=DATABASE.public(items[slot]);x=35+(j%3)*390;y=130+(j//3)*420
        draw.rounded_rectangle((x,y,x+365,y+390),radius=16,fill='white')
        image=Image.open(io.BytesIO(picture(item['id'],True)));image.thumbnail((320,285))
        canvas.paste(image,(x+(365-image.width)//2,y+10+(285-image.height)//2))
        draw.text((x+15,y+303),slot.title(),font=font(19,True),fill='#3946A3')
        for n in range(2):draw.text((x+15,y+334+n*23),item['name'][n*31:(n+1)*31],font=font(17),fill='#202C51')
    out=io.BytesIO();canvas.save(out,'PNG');return out.getvalue()


def survey_page():
    html=APP_HTML.replace('__APP_CONFIG__',json.dumps(public_config()))
    extra=r'''<script>
const COMPLETED_SURVEY_KEY='style-compass-completed-survey-v5';
let completedSurveyToken=null;
let surveyEditVersion=0;
try{completedSurveyToken=sessionStorage.getItem(COMPLETED_SURVEY_KEY)}catch(e){}
function invalidateCompletedSurvey(){
    surveyEditVersion++;
    const previous=completedSurveyToken;completedSurveyToken=null;
    try{sessionStorage.removeItem(COMPLETED_SURVEY_KEY)}catch(e){}
    if(previous)fetch('/api/survey/clear',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({survey_token:previous})}).catch(()=>{});
    const link=document.getElementById('open-studio');if(link)link.remove();
}
async function completeSurvey(preferences){
    const editVersion=surveyEditVersion;
    const response=await fetch('/api/survey/complete',{method:'POST',headers:{'Content-Type':'application/json'},
        body:JSON.stringify({answers:preferences,previous_token:completedSurveyToken})});
    const saved=await response.json();if(!response.ok)throw Error(saved.error||'Could not save your completed survey.');
    if(editVersion!==surveyEditVersion){fetch('/api/survey/clear',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({survey_token:saved.survey_token})}).catch(()=>{});throw Error('Answers changed while saving. Please finish the survey again.')}
    completedSurveyToken=saved.survey_token;
    try{sessionStorage.setItem(COMPLETED_SURVEY_KEY,completedSurveyToken);sessionStorage.removeItem('style-compass-draft-v5')}
    catch(e){invalidateCompletedSurvey();throw Error('Temporary browser storage is unavailable. Allow session storage for this local page, then finish the survey again.')}
    saved.profile.temporary_survey_expires_at=saved.expires_at;
    return saved.profile;
}
const showCompletedProfile=showProfile;
showProfile=function(result){
    showCompletedProfile(result);
    if(!completedSurveyToken)return;
    let note=document.getElementById('temporary-survey-note');
    if(!note){note=document.createElement('p');note.id='temporary-survey-note';note.className='helper';document.querySelector('#result-view .result-hero').append(note)}
    note.textContent='Your completed answers are saved temporarily in this running app for up to one hour. They are not saved to a profile file automatically.';
    let link=document.getElementById('open-studio');
    if(!link){link=document.createElement('a');link.id='open-studio';link.className='button';link.href='/';document.querySelector('#result-view .downloads').prepend(link)}
    link.textContent='Continue with saved answers';
};
// Real edits invalidate the completed snapshot. Rendering and changing survey
// tabs do not create or silently change completed answers.
$('survey-form').addEventListener('input',invalidateCompletedSurvey);
$('survey-form').addEventListener('change',invalidateCompletedSurvey);
$('survey-form').addEventListener('click',event=>{
    if(event.target.closest('.chip,.remove-color,.add-color'))invalidateCompletedSurvey();
});
$('edit-button').addEventListener('click',()=>{invalidateCompletedSurvey();saveDraft()});
$('import-file').addEventListener('change',invalidateCompletedSurvey);
// Old auto-restored preferences are intentionally ignored in this revision.
for(const key of ['style-compass-profile-v3','style-compass-matlab-profile-v4','style-compass-draft-v1','style-compass-draft-v2','style-compass-draft-v4']){
    try{localStorage.removeItem(key)}catch(e){}
}
if(completedSurveyToken){
    const restoringToken=completedSurveyToken;
    fetch('/api/survey/restore',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({survey_token:completedSurveyToken})})
    .then(async response=>{const saved=await response.json();if(!response.ok)throw Error(saved.error);
        if(completedSurveyToken!==restoringToken)return;
        mergeState(saved.profile.preferences);populate();try{sessionStorage.removeItem('style-compass-draft-v5')}catch(e){}saved.profile.temporary_survey_expires_at=saved.expires_at;showProfile(saved.profile)})
    .catch(()=>{invalidateCompletedSurvey();status('The previous temporary survey is no longer available. Complete this survey to save new answers.')});
}
</script>'''
    return html.replace('</body>',extra+'</body>')


class MatlabSurveyHandler(SurveyHandler):
    server_version='StyleCompass/4.1-completed-survey-required'

    def download(self,data,name,mime):
        self.send_response(200);self.send_header('Content-Type',mime)
        self.send_header('Content-Disposition','attachment; filename="'+name+'"')
        self.send_header('Content-Length',str(len(data)));self.send_header('Cache-Control','no-store')
        self.end_headers();self.wfile.write(data)

    def do_GET(self):
        parts=urlsplit(self.path);path=parts.path
        if path=='/':self.send_body(200,STUDIO_HTML,'text/html; charset=utf-8');return
        if path=='/survey':self.send_body(200,survey_page(),'text/html; charset=utf-8');return
        if path=='/help':self.send_body(200,HELP_HTML,'text/html; charset=utf-8');return
        if path=='/api/status':
            self.send_json(200,{'schema_version':'4.0','processor_required':'MATLAB','python_clothing_scoring':False,
                'catalog_count':len(DATABASE.items),'completed_survey_required':True,'temporary_storage_minutes':60});return
        match=re.fullmatch('/image/(\\d+)\\.jpg',path)
        if match:
            try:data=picture(int(match.group(1)),parse_qs(parts.query).get('focus',['0'])[0]=='1')
            except (ValueError,KeyError,OSError):self.send_json(404,{'error':'Product image not found.'});return
            self.send_body(200,data,'image/jpeg');return
        super().do_GET()

    def do_POST(self):
        path=urlsplit(self.path).path
        if path not in ['/api/matlab/request','/api/matlab/import','/api/board','/api/recommend','/api/look','/api/survey/complete','/api/survey/restore','/api/survey/clear']:
            return super().do_POST()
        if path in ['/api/recommend','/api/look']:
            self.send_json(409,{'error':'MATLAB processing is required. Export the survey request, run select_clothes.m, and import its result. There is no Python scoring fallback.'});return
        origin=self.headers.get('Origin')
        if origin and urlsplit(origin).netloc!=self.headers.get('Host'):self.send_json(403,{'error':'Open the app at its local address.'});return
        if self.headers.get('Content-Type','').split(';')[0]!='application/json':self.send_json(415,{'error':'Send JSON.'});return
        try:
            data=json.loads(self._read(3*1024*1024).decode('utf-8'))
            if not isinstance(data,dict):raise ValueError('Send a JSON object.')
            if path=='/api/survey/complete':
                self.send_json(200,COMPLETED_SURVEYS.complete(data.get('answers'),data.get('previous_token')));return
            if path=='/api/survey/restore':
                self.send_json(200,COMPLETED_SURVEYS.restore(data.get('survey_token')));return
            if path=='/api/survey/clear':
                COMPLETED_SURVEYS.clear(data.get('survey_token'));self.send_json(200,{'cleared':True});return
            if path=='/api/board':
                items=data.get('items',{})
                if not isinstance(items,dict) or not 1<=len(items)<=6:raise ValueError('Choose valid product IDs.')
                for slot,identifier in items.items():
                    if DATABASE.public(identifier)['slot']!=slot:raise ValueError('Wrong garment slot.')
                self.download(board(items),'outfit_board.png','image/png');return
            if path=='/api/matlab/request':
                request,profile=prepare_request(data)
                self.download(request_archive(request),'matlab_request.zip','application/zip');return
            result=validate_results(data.get('result'))
        except RequestError as error:self.send_json(error.status,{'error':str(error)})
        except (ValueError,TypeError,KeyError,UnicodeDecodeError) as error:self.send_json(400,{'error':str(error)})
        except RuntimeError as error:self.send_json(503,{'error':str(error)})
        else:self.send_json(200,result)


def main():
    global DATABASE,MODEL_CACHE_PATH
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--host',default='127.0.0.1');parser.add_argument('--port',type=int,default=8765)
    parser.add_argument('--no-browser',action='store_true');parser.add_argument('--database',type=Path)
    args=parser.parse_args()
    try:
        DATABASE=ClothingDatabase(args.database);MODEL_CACHE_PATH=DATABASE.model
        server=SurveyServer((args.host,args.port),MatlabSurveyHandler)
    except (OSError,RuntimeError,zipfile.BadZipFile) as error:parser.exit(1,str(error)+'\n')
    address='127.0.0.1' if args.host in ['0.0.0.0','localhost'] else args.host
    print(f'\nSTYLE COMPASS | MATLAB is the clothing processor\nhttp://{address}:{args.port}\n{len(DATABASE.items):,} catalog products. No recommendations until MATLAB results are imported.\nSetup/help: http://{address}:{args.port}/help\nCtrl+C stops the app.\n',flush=True)
    if not args.no_browser:
        timer=threading.Timer(.5,webbrowser.open,args=(f'http://{address}:{args.port}',));timer.daemon=True;timer.start()
    try:server.serve_forever()
    except KeyboardInterrupt:pass
    finally:server.server_close();ENGINE.close();DATABASE.close()


if __name__=='__main__':main()
