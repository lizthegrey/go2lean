#!/usr/bin/env bash
# Fetch the data of the site from GitHub into a directory: site/fetch.sh <dir>
# It only reads. It needs gh (with GH_TOKEN, or signed in) and jq.
set -euo pipefail
out=${1:?usage: site/fetch.sh <dir>}
R=repos/${GITHUB_REPOSITORY:-kitproj/go2lean}
status_comment=8211727195 # the status comment on #255
mkdir -p "$out"

# Every issue and pull request. The list must end with an empty page, so that a
# short answer is an error and not a short list.
: > "$out/pages"
done=0
for p in $(seq 1 300); do
  gh api "$R/issues?state=all&sort=created&direction=asc&per_page=100&page=$p" --jq \
    '[.[]|{n:.number,t:.title,s:.state,c:.created_at,x:.closed_at,pr:(.pull_request!=null),m:.pull_request.merged_at}]' > "$out/page"
  if [ "$(jq length "$out/page")" = 0 ]; then done=1; break; fi
  cat "$out/page" >> "$out/pages"
done
[ "$done" = 1 ] || { echo "site/fetch.sh: the list of issues does not end" >&2; exit 1; }
jq -s add "$out/pages" > "$out/issues.json"
rm "$out/page" "$out/pages"
# After the list, so that no date in it is later than this one.
date -u +%FT%TZ > "$out/at"

gh api "$R/issues/255" --jq '{at:.updated_at,body}' > "$out/bars.json"
gh api "$R/issues/comments/$status_comment" --jq '{at:.updated_at,body}' > "$out/status.json"
gh api "$R/issues/1468" --jq '{at:.updated_at,body}' > "$out/order.json"

# The last nightly run of main that ended, and its job that runs make corpus.
gh api "$R/actions/workflows/nightly-corpus.yml/runs?branch=main&status=completed&per_page=1" --jq \
  '.workflow_runs[0]|{id,at:.created_at,sha:.head_sha}' > "$out/run"
gh api "$R/actions/runs/$(jq .id "$out/run")/jobs" --jq '[.jobs[]|{name,conclusion,html_url}]' > "$out/jobs"
jq -s '.[0]+{jobs:.[1]}' "$out/run" "$out/jobs" > "$out/nightly.json"
# The log of that job ends with one line for each library: "<name> (<module>): ok — checked 220 theorems, …" or "<name>: FAIL".
# A job that was cancelled can have no log. In all other cases, no log is an error.
job=$(jq -r '.[]|select(.name=="google-uuid")|.html_url|split("/")|last' "$out/jobs")
: > "$out/nightly.txt"
if [ "$(jq -r '.[]|select(.name=="google-uuid")|.conclusion' "$out/jobs")" != cancelled ]; then
  # A newer gh does not print a text with colours without this flag, and an older one does not know it.
  colours=()
  help=$(gh api --help)
  if [[ $help == *--allow-escape-sequences* ]]; then colours=(--allow-escape-sequences); fi
  gh api ${colours[@]+"${colours[@]}"} "$R/actions/jobs/$job/logs" > "$out/log"
  sed -n '/== corpus summary/,$p' "$out/log" | sed 's/^[^ ]* //' > "$out/nightly.txt"
  rm "$out/log"
fi
rm "$out/run" "$out/jobs"
