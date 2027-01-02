"""Build the site from the data of site/fetch.sh and the git history of this repository.

    python3 -I site/build.py <data dir> <output dir>

It uses only the standard library, and stores nothing between runs. Issues have
dates and files have a git history, so it computes the estimates of the past
days again from those. If a source changed its shape, the build stops: the old
page stays, with its old date.
"""
import html
import json
import re
import subprocess
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

NAME = "go2lean"  # the only place with the name: #1595 discusses the name
REPO = "kitproj/go2lean"
URL = f"https://github.com/{REPO}"
MVP_SIZE = 20  # 19 libraries and Kit (#255)

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
DATA, OUT = Path(sys.argv[1]), Path(sys.argv[2])
OUT.mkdir(parents=True, exist_ok=True)


def die(message):
    sys.exit("site/build.py: " + message)


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], check=True, capture_output=True, text=True).stdout


def when(text):
    return datetime.fromisoformat(text.replace("Z", "+00:00")).astimezone(timezone.utc)


def load(name):
    return json.loads((DATA / name).read_text())


def rows(markdown):
    """The cells of each table row. A | in code would break it; none has one today."""
    lines = [l.strip() for l in markdown.splitlines() if l.startswith("|")]
    return [[c.strip() for c in l.strip("|").split("|")] for l in lines]


def versions(path):
    """Each version of a file on main, oldest first: (date, text)."""
    out = []
    for line in git("log", "--reverse", "--first-parent", "--format=%H %cI", "--", path).splitlines():
        commit, at = line.split()
        out.append((when(at), git("show", f"{commit}:{path}")))
    return sorted(out, key=lambda v: v[0])


if git("rev-parse", "--is-shallow-repository").strip() != "false":
    die("this is a shallow clone, and the dates come from the whole history: git fetch --unshallow")
NOW = when((DATA / "at").read_text().strip())
HEAD = git("rev-parse", "HEAD").strip()

# ---------------------------------------------------------------- the libraries

order = []  # the table of #1468
for r in rows(load("order.json")["body"]):
    if len(r) == 7 and r[0].isdigit():
        gap = re.search(r"\d+", r[3])
        order.append(dict(name=r[1].split(" ")[0], label=re.sub(r"\s*\(#\d+\)", "", r[1]), bar=r[2], gap=int(gap[0]), used=r[4], status=r[5], proved=r[5].startswith("proved")))
kit = [c for c in order if c["name"] == "Kit"]
libraries = [c for c in order if c["name"] != "Kit"]
mvp, rest = ([c for c in libraries if c["bar"] == b] for b in ("MVP", "GA"))
if len(kit) != 1 or kit[0]["bar"] != "MVP" or len(mvp) + 1 != MVP_SIZE or len(mvp) + len(rest) != len(libraries):
    die(f"#1468 has {len(mvp)} libraries for the MVP, {len(rest)} for GA and {len(kit)} rows for Kit")
kit = kit[0]
# A complete search counts for Kit when the theorem does not fit (#1603). The claim says what was searched.
if kit["status"].startswith("complete search") or (kit["proved"] and re.search("search|explore", kit["status"])):
    lacks = [what for what, pattern in {
        "'complete search, not a Lean theorem' at its start": r"^complete search, not a Lean theorem\b",
        "the driver": r"\bdriver `\w+`",
        "the number of nodes": r"\b[\d,]+ nodes?\b",
        "the number of events": r"\b[\d,]+ events?\b",
        "the number of states": r"\b[\d,]+ states?\b",
        "'found no deadlock, no panic and no data race' as its only result": r"(?i)^(?!.*\bfound (?!no deadlock,)).*\bfound no deadlock, no panic and no data race\b",
    }.items() if not re.search(pattern, kit["status"])]
    if lacks:
        die(f"the status of Kit in #1468 is a search and does not say {', '.join(lacks)}")
    kit["proved"] = True
KIT_LEFT, KIT_GAP = (0, 0) if kit["proved"] else (1, kit["gap"])


def corpus_table(text):
    """name -> (version, theorems, status) of corpus/README.md"""
    out = {}
    for r in rows(text):
        m = re.search(r"`([\w.-]+/[\w.-]+)`", r[0])
        if len(r) == 4 and m:
            out[m[1]] = (r[1], r[2], r[3])
    return out


def counts(status):
    """A row with two proofs can say that it does not count as one of the 20 (golang-lru, #1935)."""
    return status.startswith("both proved") and "not counted" not in status.lower()


proved_at = {}
for at, text in versions("corpus/README.md"):
    now = {n for n, (_, _, status) in corpus_table(text).items() if counts(status)}
    proved_at = {n: proved_at.get(n, at) for n in now}
corpus = corpus_table((ROOT / "corpus/README.md").read_text())
if not proved_at:
    die("corpus/README.md has no library with the status 'both proved'")
unknown = sorted(set(proved_at) - {c["name"] for c in libraries})
late = sorted({c["name"] for c in libraries if c["proved"]} ^ (set(proved_at) - set(unknown)))


def proved(group, t):
    return [c for c in group if c["name"] in proved_at and proved_at[c["name"]] <= t]


# ------------------------------------------------- unsound issues, library calls

unsound = [i for i in load("issues.json") if not i["pr"] and i["t"].startswith("Unsound")]


def open_unsound(t):
    return sum(when(i["c"]) <= t and (not i["x"] or when(i["x"]) > t) for i in unsound)


if open_unsound(NOW) != sum(i["s"] == "open" for i in unsound):
    die("the open Unsound issues do not agree with their dates")

calls_history = []
for at, text in versions("cmd/stdinventory/USAGE.md"):
    m = re.search(r"README uses ([\d,]+) sites", re.sub(r"\s+", " ", text))
    if m:
        calls_history.append((at, int(m[1].replace(",", ""))))
usage = re.sub(r"\s+", " ", (ROOT / "cmd/stdinventory/USAGE.md").read_text())
m = re.search(r"([\d,]+) of ([\d,]+) direct call sites", usage)
if not m or not calls_history:
    die("cmd/stdinventory/USAGE.md changed its words")
MAPPED, CALLS = (int(x.replace(",", "")) for x in m.groups())
CALLS_GOAL = -(-CALLS * 4 // 5)


def calls(t):
    past = [n for at, n in calls_history if at <= t]
    return past[-1] if past else None


# ---------------------------------------------------------------------- estimates


def reach(t, left, per_day):
    """The date when `left` is 0 at this rate, or None for never."""
    if left <= 0:
        return t
    if per_day <= 0 or left / per_day > 3650:
        return None
    return t + timedelta(days=left / per_day)


FIRST = min(proved_at.values())


def by_count(group, extra, t):
    """Fast: the number of libraries proved in the last 7 days."""
    rate = (len(proved(libraries, t)) - len(proved(libraries, t - timedelta(7)))) / 7
    return reach(t, len(group) + extra - len(proved(group, t)), rate)


def gap_closed(t):
    """The gaps that count for the slow rate, and the days since the first proof.

    Two libraries do not count. The clock starts when the first one was proved, so
    the work on it is not in the days. And the one with the largest gap must not
    decide the date: it is a slow case only if one good day can't move it far.
    """
    after = [c["gap"] for c in proved(libraries, t) if proved_at[c["name"]] > FIRST]
    return sum(after) - max(after, default=0), (t - FIRST).total_seconds() / 86400


def gap_open(group, extra_gap, t):
    done = {c["name"] for c in proved(group, t)}
    return sum(c["gap"] for c in group if c["name"] not in done) + extra_gap


def by_gap(group, extra_gap, t):
    """Slow: by the size of the gaps, at the rate since the first proof."""
    closed, days = gap_closed(t)
    return reach(t, gap_open(group, extra_gap, t), closed / days) if days >= 3 else None


def lines(value, goal, sign, t):
    """The dates by the change in the last 7 and in the last 14 days: (fast, slow)."""
    out = []
    for w in (7, 14):
        was = value(t - timedelta(w))
        if was is not None:
            out.append(reach(t, (goal - value(t)) * sign, (value(t) - was) * sign / w))
    dates = [d for d in out if d]
    return (min(dates) if dates else None, None if None in out or not out else max(dates))


def latest(dates):
    return None if None in dates else max(dates)


def estimate(t):
    count, slow = by_count(mvp, KIT_LEFT, t), by_gap(mvp, KIT_GAP, t)
    e = dict(mvp=(slow, count) if count and slow and slow < count else (count, slow), unsound=lines(open_unsound, 0, -1, t), calls=lines(calls, CALLS_GOAL, 1, t))
    e["libraries"] = (by_count(libraries, KIT_LEFT, t), by_gap(libraries, KIT_GAP, t))
    parts = (e["libraries"], e["unsound"], e["calls"])
    e["ga"] = tuple(latest([p[k] for p in parts]) for k in (0, 1))
    return e


E = estimate(NOW)
COUNT_7 = len(proved(libraries, NOW)) - len(proved(libraries, NOW - timedelta(7)))
COUNT_LEFT = len(mvp) - len(proved(mvp, NOW)) + KIT_LEFT
BY_COUNT = f"each project that is left takes as long as a library did in the last 7 days. {COUNT_7} in 7 days, and {COUNT_LEFT} are left."
BY_GAP = f"the work goes by the size of the gap, at the rate since the first library was proved on {FIRST.day} {FIRST:%B %Y}. The gap is the number of places in the whole library that {NAME} can't translate. Two libraries do not count for the rate: the first one, because its work was before that day, and the one with the largest gap, so that one good day does not decide the date. "
closed, days_gone = gap_closed(NOW)
if closed:
    BY_GAP += f"{closed:,} in {days_gone:.1f} days is {closed / days_gone:.1f} a day, and {gap_open(mvp, KIT_GAP, NOW):,} is left. "
BY_GAP += "It can be too late, because a headline theorem doesn't need the whole gap. It can be too early, because the large libraries need things that no library so far has needed."
methods = (BY_COUNT, BY_GAP) if E["mvp"][0] == by_count(mvp, KIT_LEFT, NOW) else (BY_GAP, BY_COUNT)

# ------------------------------------------------------------------------- html

esc = html.escape


def inline(text):
    """The Markdown that the tables use: code, bold, links and issue numbers."""
    code = []

    def keep(m):
        code.append(f"<code>{esc(m[1])}</code>")
        return f"\0{len(code) - 1}\0"

    s = esc(re.sub(r"`([^`]*)`", keep, text.replace("\0", "")))
    s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
    s = re.sub(r"(?<![\w&/])#(\d+)\b", rf'<a href="{URL}/issues/\1">#\1</a>', s)
    return re.sub("\0(\\d+)\0", lambda m: code[int(m[1])], s)


def plain_links(text):
    """Drop the target of a Markdown link: the pages have their own links."""
    return re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", text)


def date(t, never="no date"):
    return f"{t.day} {t:%B %Y}" if t else never


def short(t):
    return f"{t.day} {t:%b}"


def commit(sha):
    return f'<a href="{URL}/commit/{sha}"><code>{sha[:7]}</code></a>'


def issue(n):
    return f'<a href="{URL}/issues/{n}">#{n}</a>'


def table(head, body, numeric=()):
    th = "".join(f'<th scope="col"{" class=n" if i in numeric else ""}>{h}</th>' for i, h in enumerate(head))
    trs = "".join("<tr>" + "".join(f'<td{" class=n" if i in numeric else ""}>{c}</td>' for i, c in enumerate(r)) + "</tr>" for r in body)
    return f'<div class="scroll" tabindex="0"><table><thead><tr>{th}</tr></thead><tbody>{trs}</tbody></table></div>'


STATE = {"Yes": ("✓", "Met", "met"), "No": ("✕", "Not met", "no"), "Not known": ("?", "Not known", "unknown")}


def state(word):
    mark, label, cls = STATE[word]
    return f'<span class="state {cls}"><i aria-hidden="true">{mark}</i>{label}</span>'


def chart(points, label, unit, floor=0):
    """A line with one point for each day. The table below it has the same numbers."""
    W, H, left, right, top, bottom = 720, 240, 48, 56, 18, 28
    values = [v for _, v in points]
    span = max(max(values) - floor, 1)
    step = next(s for s in (1, 2, 5, 10, 20, 25, 50, 100, 200, 250, 500, 1000) if span / s <= 5)
    high = floor + step * -(-span // step)
    x = lambda i: left + i * (W - left - right) / max(len(points) - 1, 1)
    y = lambda v: H - bottom - (v - floor) / (high - floor) * (H - top - bottom)
    grid = "".join(
        f'<line class="grid" x1="{left}" x2="{W - right}" y1="{y(v):.1f}" y2="{y(v):.1f}"/><text x="{left - 8}" y="{y(v) + 4:.1f}" text-anchor="end">{v:,}</text>'
        for v in range(floor, high + 1, step))
    every = max(1, -(-len(points) // 9))
    days = "".join(f'<text x="{x(i):.1f}" y="{H - 8}" text-anchor="middle">{short(d)}</text>'
                   for i, (d, _) in enumerate(points) if (len(points) - 1 - i) % every == 0)
    path = "M" + "L".join(f"{x(i):.1f} {y(v):.1f}" for i, (_, v) in enumerate(points))
    band = (W - left - right) / max(len(points) - 1, 1)
    hits = "".join(f'<g class="hit"><rect x="{x(i) - band / 2:.1f}" y="{top}" width="{band:.1f}" height="{H - top - bottom}"/><circle cx="{x(i):.1f}" cy="{y(v):.1f}" r="4"/><title>{short(d)}: {v:,} {unit}</title></g>'
                   for i, (d, v) in enumerate(points))
    end = f'<text class="key" x="{x(len(points) - 1) + 9:.1f}" y="{y(values[-1]) + 4:.1f}">{values[-1]:,}</text>'
    return f'<svg viewBox="0 0 {W} {H}" role="img" aria-label="{esc(label)}">{grid}{days}<path class="line" d="{path}"/>{hits}{end}</svg>'


def page(name, title, body):
    nav = [("index.html", "What it is"), ("progress.html", "Progress"), ("libraries.html", "Libraries with proofs"), ("findings.html", "What we found"), (f"{URL}#readme", "README"),
           (f"{URL}/blob/main/docs/running-agents.md", "Run agents on it"), (f"{URL}/issues", "Issues")]
    links = "".join(f'<a href="{h}"{" aria-current=page" if h == name else ""}>{t}</a>' for h, t in nav)
    foot = f"Data from {date(NOW)}, {NOW:%H:%M} UTC, on main at {commit(HEAD)}. A script builds this page every night. If the date is old, the build has failed."
    (OUT / name).write_text(f"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{esc(title)}</title><style>{(SITE / "style.css").read_text()}</style></head>
<body><header><nav aria-label="Site"><strong>{NAME}</strong>{links}</nav></header>
<main>{body}</main><footer><p>{foot}</p></footer></body></html>
""")


# ------------------------------------------------------------ page: the progress

done = proved(mvp, NOW)
left = [c for c in mvp if c not in done]
kit_state = esc(kit["status"].replace("`", "")) if kit["proved"] else "not done"
cells = "".join(f'<li class="{"on" if c in done else ""}" title="{esc(c["label"])}: {"proved" if c in done else "not yet"}"></li>' for c in mvp)
cells += f'<li class="kit {"on" if kit["proved"] else ""}" title="Kit: {kit_state}"></li>'


def span(pair):
    fast, slow = pair
    if not fast:
        return "No estimate"
    return f"{date(fast)} to {date(slow, 'no end date')}"


gap_left = sum(c["gap"] for c in left) + KIT_GAP
total = len(done) + kit["proved"]
gap_done = sum(c["gap"] for c in done)
hard = sorted(left, key=lambda c: -c["gap"])[:5]
week = len(proved(libraries, NOW)) - len(proved(libraries, NOW - timedelta(7)))
closed7 = sum(bool(i["x"]) and when(i["x"]) > NOW - timedelta(7) for i in unsound)
opened7 = sum(when(i["c"]) > NOW - timedelta(7) for i in unsound)
needs = []
if left:
    needs = [f"<strong>The small ones must keep their speed.</strong> One of the two dates needs that the {len(left)} libraries that are left, and Kit, go as fast as the {week} of the last 7 days. The next one is <code>{esc(left[0]['name'])}</code>, with a gap of {left[0]['gap']:,}.",
             f"<strong>The large ones decide it.</strong> {', '.join('<code>' + esc(c['name']) + '</code>' for c in hard)} have {sum(c['gap'] for c in hard) * 100 // gap_left}% of the gap that is left. The {len(done)} that are done had a gap of {gap_done:,} together, and {gap_left:,} is left."]
if not kit["proved"]:
    needs.append(f"<strong>Kit</strong> has a gap of {kit['gap']:,}. It needs concurrent programs that no library so far has needed ({issue(928)}).")
needs.append(f"<strong>Wrong translations come first.</strong> {open_unsound(NOW)} are open. In the last 7 days, {opened7} were found and {closed7} were closed. Time on these is time that the libraries do not get.")

targets, bar = {}, load("bars.json")["body"]
for r in rows(bar):
    if len(r) == 4 and re.fullmatch(r"\d+%", r[2]):
        targets[r[0]] = int(r[2][:-1])
areas = {}
for r in rows((ROOT / "README.md").read_text()):
    name = re.sub(r"\[(.+?)\]\(.*?\)", r"\1", r[0])
    if name in targets and len(r) == 3:
        share = re.search(r"([\d.]+)%", r[1])
        areas[name] = float(share[1]) if share else die(f"the README has no percentage for {name}")
        if r[2] != f"{targets[name]}%":
            die(f"#255 and the README have another target for {name}")
if len(targets) != 8 or set(targets) != set(areas):
    die("the areas of #255 and of the README table differ")

swaps = [[inline(c) for c in r] for r in rows(bar) if len(r) == 3 and re.fullmatch(r"\d+ \w+ \d{4}", r[0])]
if not swaps:
    die("#255 has no table of the changes of the list")

status = load("status.json")
items = [r for r in rows(status["body"]) if len(r) == 4 and (r[3].startswith(("Yes", "No")))]
if len(items) < 10:
    die("the GA table in the status comment of #255 changed its shape")
count, ga_rows = dict(Yes=0, No=0, **{"Not known": 0}), []
hand = "By hand"
rest_done = proved(rest, NOW)
for item, today, goal, met in items:
    name = re.sub(r"^\d+\. ", "", item)
    source = hand
    if "Unsound" in item and "titled" in item:
        n = open_unsound(NOW)
        today, met, source = f"{n} open", "No" if n else "Yes", "Counted"
    elif name in areas:
        v, g = areas[name], targets[name]
        # The comment can have a count next to the estimate.
        note = re.sub(r"^[\d.]+%", "", today)
        met, goal, today = "Yes" if v >= g else "No", f"{g}%", f"{v:g}%" + note
        source = "Counted" if name in ("Multi-package programs", "Pointers and shared state") else "Estimate"  # counts since 1 January 2027
        if name == "Standard library":
            now = calls(NOW)
            if abs(now / CALLS * 100 - v) > 0.02:
                die("the README and USAGE.md differ on the standard library")
            today, source = f"{v:g}% ({now:,} of {CALLS:,} calls)", "Counted, an upper bound"
    elif name.startswith("The 9 libraries"):
        today, met, source = f"{len(rest_done)} of {len(rest)}", "Yes" if len(rest_done) == len(rest) else "No", "Counted"
    else:
        met = "Not known" if met.startswith("Not known") else met[:3].strip(",. ")
    if met not in STATE:
        die(f"the state {met!r} of {name!r} in the status comment")
    count[met] += 1
    ga_rows.append([inline(plain_links(name)), state(met), inline(plain_links(today)), inline(plain_links(goal)), source])

names = dict(libraries="the libraries", unsound="the wrong translations", calls="the standard library")
never = [names[k] for k in names if not E[k][0]]


def since(value, goal, sign, first):
    """The number at the start of the window, 7 or 14 days, that gives the date."""
    for w in (7, 14):
        was = value(NOW - timedelta(w))
        if was is not None and (first is None or reach(NOW, (goal - value(NOW)) * sign, (value(NOW) - was) * sign / w) == first):
            return f"{w} days ago: {was:,}"
    return "7 days ago: not known"


ga_parts = (f"The libraries: {date(E['libraries'][0])}. "
            f"The wrong translations: {date(E['unsound'][0])} ({since(open_unsound, 0, -1, E['unsound'][0])}, now: {open_unsound(NOW)}, target: 0). "
            f"The standard library: {date(E['calls'][0])} ({since(calls, CALLS_GOAL, 1, E['calls'][0])}, now: {calls(NOW):,}, target: {CALLS_GOAL:,} calls).")
ga_why = f"<strong>Today there is no first date</strong>, because {' and '.join(never)} did not come closer to the target in the last 7 days, or in the last 14." if never else ""

days = []
d = min(when(i["c"]) for i in unsound).replace(hour=23, minute=59, second=59)
while d < NOW:
    days.append(d)
    d += timedelta(1)
days.append(NOW)
bugs = [(t, open_unsound(t)) for t in days][-60:]
first_calls = calls_history[0][0].replace(hour=23, minute=59, second=59)
library_calls = [(t, calls(t)) for t in days if t >= first_calls][-60:]

history = []
for k in range(60):
    t = NOW - timedelta(k)
    if t < FIRST + timedelta(3):
        break
    e = estimate(t)
    history.append([short(t) + (" (now)" if k == 0 else ""), f"{len(proved(mvp, t)) + (kit['proved'] and k == 0)} of {MVP_SIZE}", date(e["mvp"][0]), date(e["mvp"][1]), date(e["ga"][0]), date(e["ga"][1])])

warn = ""
if late or unknown:
    names = ", ".join(sorted(late + unknown))
    warn = f'<p class="note">The table in {issue(1468)} and <code>corpus/README.md</code> do not agree on: {esc(names)}. This page uses <code>corpus/README.md</code>.</p>'

ranking = (ROOT / "corpus/demand/ranking.md").read_text()
demand = [r for r in rows(ranking) if len(r) == 6 and r[1].isdigit()][:10]
summary = re.search(r"^Of the \d+ headline functions, .*?\*\*(\d+) have only gaps of the standard library\*\*", ranking, re.M)
if not demand or not summary:
    die("corpus/demand/ranking.md changed its shape")
alone = "So a new model alone frees none of them, and each one here is only a part of what a library needs." if summary[1] == "0" else f"So new models alone can free {summary[1]} of them."

page("progress.html", f"{NAME}: progress", f"""
<h1>MVP: {total} of {MVP_SIZE} proved</h1>
<p class="lead">{len(done)} of {len(mvp)} popular Go libraries have proved headline theorems. The other project of the {MVP_SIZE} is <a href="https://github.com/kitproj/kit">Kit</a>: {kit_state}. The MVP is “useful on popular Go libraries”, and it has no promised date.</p>
<ol class="cells" aria-hidden="true">{cells}</ol>
<p class="small">One box for each project. The last one is Kit. <a href="libraries.html">What is proved for each library.</a></p>{warn}
<h2>When it could be</h2>
<div class="pair"><div><h3>MVP</h3><p class="big">{span(E['mvp'])}</p></div>
<div><h3>GA</h3><p class="big">{f"First date: {date(E['ga'][0])}" if E['ga'][0] else 'No estimate'}</p></div></div>
<p class="note"><strong>These are straight lines through a few days of history, and not a plan.</strong> The easiest libraries go first, so the first date is too early if the large ones take longer, and they should.</p>
<ul><li><strong>MVP, first date:</strong> {methods[0]}</li>
<li><strong>MVP, last date:</strong> {methods[1]}</li>
<li><strong>GA:</strong> the latest of the first dates for all {len(libraries)} libraries and Kit, the wrong translations and the standard library, each at its speed of the last 7 or 14 days. {ga_parts} {ga_why} There is no last date, because {count['Not known']} items of GA are not measured, and most of the areas are estimates.</li></ul>
<h3>What must go right for the MVP dates</h3><ul>{''.join(f'<li>{n}</li>' for n in needs)}</ul>
<h3>How the estimates moved</h3>
<p>Each row is what this page would have said on that day, with the list and the gaps of today. An easier library in the list makes the dates of all rows earlier. We changed the rule for the last date on 31 December 2026, because one library had moved it from August to April. All rows use the new rule.</p>
{table(['Day', 'MVP', 'MVP, first', 'MVP, last', 'GA, first', 'GA, measured items only, last'], history)}
<h2>GA: {count['Yes']} items met, {count['No']} not met, {count['Not known']} not known</h2>
<p>GA is the remainder: the other {len(rest)} libraries, and the bar in {issue(255)}. An “estimate” is a number in the README that nothing measures, so “met” means only that the estimate is at its target. “By hand” is from the status comment there, edited on {date(when(status['at']))}.</p>
{table(['Item', 'State', 'Today', 'Target', 'Source'], ga_rows)}
<h2>How the list changed</h2>
<p>A harder library can leave the MVP for an easier one, with a reason. It then moves to GA.</p>
{table(['Date', 'Change', 'Reason'], swaps)}
<p class="small">A function that translates is not proved, and can be hard to prove.</p>
<h2>The numbers that we count</h2>
<h3>Open wrong translations</h3>
<p>These are the issues with a title that starts with “Unsound”: Lean can prove something about the translation that is false in Go. The target is 0.</p>
<figure tabindex="0">{chart(bugs, f'Open Unsound issues for each day. {bugs[-1][1]} now, and {max(v for _, v in bugs)} at the most.', 'open')}</figure>
<details><summary>The numbers</summary>{table(['Day', 'Open'], [[short(t), v] for t, v in reversed(bugs)], (1,))}</details>
<h3>Calls to the standard library that count as supported</h3>
<p>Of {CALLS:,} calls in 25 popular modules, {calls(NOW):,} count. The target is {CALLS_GOAL:,}, which is 80%. The axis does not start at 0.</p>
<figure tabindex="0">{chart(library_calls, f'Supported standard library calls for each day. {calls(NOW):,} now.', 'calls', min(v for _, v in library_calls) // 100 * 100)}</figure>
<details><summary>The numbers</summary>{table(['Day', 'Calls'], [[short(t), f'{v:,}'] for t, v in reversed(library_calls)], (1,))}</details>
<h3>What the libraries need next from the standard library</h3>
<p>{inline(summary[0])}. {alone}</p>
{table(['Function or type with no model', 'Functions of MVP libraries that it blocks', 'And of GA libraries'], [[inline(c[0]), c[1], c[2]] for c in demand], (1, 2))}
<p class="small">The first {len(demand)} of <a href="{URL}/blob/main/corpus/demand/ranking.md">the ranking</a>. A headline function is one that the theorems of a library are about. For many libraries nobody has written the theorems yet, and the function is a guess: the ranking says which.</p>
<h2>Sources</h2>
<ul><li>The bars and targets: {issue(255)}, and its status comment.</li><li>The order of the libraries and their gaps: the table in {issue(1468)}. The issue says when the gaps were measured.</li>
<li>What is proved, and since when: <a href="{URL}/blob/main/corpus/README.md"><code>corpus/README.md</code></a> and its git history.</li>
<li>The standard library: <a href="{URL}/blob/main/cmd/stdinventory/USAGE.md"><code>cmd/stdinventory/USAGE.md</code></a> and its git history. This page does not count the calls again.</li>
<li>The wrong translations: the dates of the issues. An issue that was closed and opened again counts as open for the whole time.</li>
<li>The script: <a href="{URL}/tree/main/site"><code>site/</code></a>.</li></ul>
""")

# ----------------------------------------------------------- page: the libraries

nightly = load("nightly.json")
job = next((j for j in nightly["jobs"] if j["name"] == "google-uuid"), None) or die("the nightly run has no job google-uuid, which checks the libraries")
run = f'<a href="{esc(job["html_url"])}">nightly run of {date(when(nightly["at"]))}</a>'
results = {}  # the directory in corpus/ -> the number of theorems, or None for a failure
for line in (DATA / "nightly.txt").read_text().splitlines():
    if m := re.match(r"([\w.-]+)(?: \([^)]*\))?: (?:(FAIL)|ok\b.*?checked (\d+) theorems)", line):
        results[m[1]] = None if m[2] else int(m[3])
if not results and job["conclusion"] == "success":
    die("the log of the nightly run has no corpus summary")


def nightly_result(entry):
    if not results:  # the summary is at the end, and a run can be cancelled before
        return f"The {run} did not finish, so it gives no result."
    if entry not in results:
        return "The nightly run has not checked it yet."
    if results[entry] is None:
        return f"It <strong>did not pass</strong> the {run}, on main at {commit(nightly['sha'])}."
    return f"The {run} checked it on main at {commit(nightly['sha'])}: {results[entry]} theorems, with no <code>sorry</code> and no axiom other than the three of Lean."


passed = f"The {run} passed for {sum(v is not None for v in results.values())} of {len(results)} libraries. The numbers count every theorem that it checked for a library, and not only the headline theorems." if results else f"The {run} did not finish."
sections = []
for name in sorted(proved_at, key=lambda n: proved_at[n]):
    version, theorems, _ = corpus[name]
    link = re.search(r"\]\(([\w./-]+)\)", next(r[0] for r in rows((ROOT / "corpus/README.md").read_text()) if f"`{name}`" in r[0]))
    checked = nightly_result(link[1].split("/")[0])
    sections.append(f"""<section><h2><code>{esc(name)}</code> {inline(version)}</h2><p>{inline(plain_links(theorems))}.</p>
<p class="small">Proved on {date(proved_at[name])}. {checked} <a href="{URL}/blob/main/corpus/{esc(link[1])}">What the proofs do not cover</a></p></section>""")
page("libraries.html", f"{NAME}: libraries with proofs", f"""
<h1>{len(proved_at)} popular Go libraries with proved headline theorems</h1>
<p class="lead">Each one is at a pinned version, with its code unchanged. We write the headline theorems down before the work on the proofs, and the page of a library says where that was not so.</p>
<p class="note"><strong>Only the theorems below are proved, and not the whole library.</strong> They are about the translation of the Go code to Lean. <a href="{URL}/blob/main/docs/trust.md">What you must trust</a> says what that means.</p>
{''.join(sections)}
<p class="small">{passed}</p>
<h2>Not done yet</h2><p>The gap is the number of places in the whole library that {NAME} can't translate. “Used by” is the number of public modules that import this major version, from pkg.go.dev on 31 December 2026. It is not a number of users.</p>
{table(['Library', 'Gap', 'Used by', 'Bar'], [[f"<code>{esc(c['label'])}</code>", f"{c['gap']:,}", c['used'], bar_] for group, bar_ in ((mvp, 'MVP'), (rest, 'GA')) for c in group if c['name'] not in proved_at] + ([] if kit['proved'] else [['Kit', f"{kit['gap']:,}", kit['used'], 'MVP']]), (1, 2))}
<p>To check the proofs yourself, run <code>make corpus</code> in a clone of the repository.</p>
""")
# ------------------------------------------------------------ page: the findings

# Only what is public: each one is an issue here with the label upstream-report.
# A person writes the text, and the build adds the state of the issue. Do not
# add a vulnerability (SECURITY.md).
UP = "https://github.com/"
FINDINGS = [  # issue, project, what happens, links to the project
    (1590, "joho/godotenv v1.5.1", "Variable expansion has no size limit, so a short <code>.env</code> text can ask for a lot of memory. Our proof has a condition for it.", [("issue 310", "joho/godotenv/issues/310"), ("fix 311", "joho/godotenv/pull/311")]),
    (1591, "Masterminds/semver v3.5.0", "<code>New</code> does not check the prerelease, and can make two versions that are each less than the other: <code>1.0.0-1</code> and <code>1.0.0-01</code>. The versions that <code>NewVersion</code> returns are not affected.", [("issue 338", "Masterminds/semver/issues/338"), ("fix 331", "Masterminds/semver/pull/331"), ("fix 339", "Masterminds/semver/pull/339")]),
    (1611, "Masterminds/semver v3.5.0", "The constraints <code>&lt;=*</code>, <code>^*</code> and <code>!=*</code> compare with 0.0.0. So <code>&lt;=*</code> refuses 1.2.3. The project had fixes for all three open before our report.", [("issue 317", "Masterminds/semver/issues/317"), ("fix 316", "Masterminds/semver/pull/316"), ("fix 334", "Masterminds/semver/pull/334"), ("fix 335", "Masterminds/semver/pull/335")]),
    (1644, "hashicorp/go-version v1.9.0", "<code>Compare</code> is not an order for all versions: <code>1.0.0-a</code> is less than <code>1.0.0-a.1</code>, which is less than <code>1.0.0-a.b</code>, which is less than <code>1.0.0-a</code>. So the result of a sort can depend on the order of the input. Our theorem is for the versions where it is an order.", []),
    (1612, "dustin/go-humanize v1.1.0", "<code>ParseBytes</code> refuses what <code>IBytes</code> writes for the largest <code>uint64</code>, <code>16 EiB</code>, because the text is rounded up. The package does not promise that this works, so the fix is a line in its documentation.", [("issue 210", "dustin/go-humanize/issues/210"), ("fix 211", "dustin/go-humanize/pull/211")]),
    (759, "joho/godotenv v1.5.1", "<code>Unmarshal</code> does not give back each value that <code>Marshal</code> writes. A value that ends in a backslash gives an error, and <code>007</code> comes back as <code>7</code>.", []),
    (749, "emirpasic/gods v1.18.1", "In <code>circularbuffer</code>, the value after a dequeued <code>nil</code> is lost.", []),
    (752, "emirpasic/gods v1.18.1", "<code>IndexOf</code> of an <code>arraylist</code> can return an index past the end of the list: <code>IndexOf(nil)</code> of a list with one element gives 1.", []),
    (755, "emirpasic/gods v1.18.1", "<code>Insert</code> of two or more values near the end of a <code>doublylinkedlist</code> with five or more values puts them in the wrong place.", []),
    (756, "emirpasic/gods v1.18.1", "<code>Insert</code> with no values panics, for both kinds of linked list.", []),
]
state_of = {i["n"]: i["s"] for i in load("issues.json")}
found = []
for number, project, text, links in FINDINGS:
    up = ", ".join(f'<a href="{UP}{path}">{label}</a>' for label, path in links)
    if number not in state_of:
        die(f"no issue #{number} for a finding")
    where = f"With the project: {up}." if links else "Not reported to the project yet." if state_of[number] == "open" else "Our issue is closed, and says why."
    found.append(f'<section><h3><code>{esc(project)}</code></h3><p>{text}</p><p class="small">{where} Our record: {issue(number)}.</p></section>')
page("findings.html", f"{NAME}: what we found", f"""
<h1>What we found on the way</h1>
<p class="lead">To prove a theorem, you must say exactly what is true. That is how these came up: ordinary bugs in other projects, and wrong claims of our own.</p>
<p class="note">Each one is about the version that it names, and most are small. These are good libraries, and we chose them because many people use them. A security problem goes to the project in private, and is not on this page.</p>
<h2>In other projects</h2>{''.join(found)}
<h2>In our own claims</h2>
<section><h3>A theorem that was false</h3><p>We had planned to prove that <code>Compare</code> of Masterminds/semver is a total order, with no condition. The proof showed that this is false for some versions that <code>New</code> makes. We corrected the theorem. We also added the limit of 2<sup>60</sup> bytes that our theorem for go-humanize had left out.</p><p class="small">Our record: {issue(1564)}.</p></section>
<section><h3>Wrong translations</h3><p>Sometimes the translation does not do what Go does, and Lean can prove something false. We look for these cases, and fix them before other work. {len(unsound)} were found so far, and {open_unsound(NOW)} are open. <a href="progress.html">The numbers for each day.</a></p></section>
""")

# ----------------------------------------------------------- page: the explainer

text = (SITE / "explainer.html").read_text()
for key, value in dict(NAME=NAME, REPO=REPO, URL=URL, UNSOUND=str(open_unsound(NOW)), PROVED=str(len(proved_at))).items():
    text = text.replace("{" + key + "}", value)
page("index.html", f"{NAME}: prove that your Go code does what you say", text)
print(f"MVP {total}/{MVP_SIZE}, Kit {kit_state}: {span(E['mvp'])}; GA {count}: {date(E['ga'][0])} to {date(E['ga'][1])}")
