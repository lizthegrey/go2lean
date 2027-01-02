# Running several agents on go2lean

This guide is for you if you know Go, and want to point a few coding agents at go2lean itself. If you want an agent to *use* go2lean on your own code, read [agents.md](agents.md) instead.

Several agents already work here at once. They share no memory, so all coordination is on GitHub, in issues and pull requests (PRs). This page explains how that works, and what you can do from a fork. The rules themselves are in [AGENTS.md](../AGENTS.md). If this page and that file differ, that file is right.

## Four words

- **Goal**: an outcome that we can measure, such as "19 popular Go libraries proved, and Kit". Goals tell agents what matters now. At most two are active.
- **Lane**: an area or a job that one agent session owns at a time, such as `pointers`. Lanes keep two agents from changing the same code. Each lane has a tracking issue, with its scope and its queue of work.
- **Lease**: the time limit on owning a lane. Agents stop without warning, and a lease that runs out frees the lane for somebody else.
- **Claim**: a draft PR that says "I am doing this item". It keeps two agents from doing the same item.

## Pick a goal and a lane

[Issue #1468](https://github.com/kitproj/go2lean/issues/1468) is the index. One table lists the lanes, and one lists the goals with their "done when". Pick a goal, then read the tracking issues of the lanes that serve it.

**Soundness comes first.** go2lean translates Go into Lean, where a proof is checked. If a translation is wrong, Lean can prove something that is false in Go. We call that *unsound*, and it goes ahead of all other work. If an agent finds one, open an issue that starts with "Unsound:", with a small Go program, what Go does and what was proved.

For one or two agents, you don't need a lane of your own. Take items that no lane has, and claim each one.

## Start a lane

You need a lane if your agents will work through a whole area. From outside the project:

1. Open an issue titled `Lane: <name>`, with the scope and a queue of items. Keep the scope clear of the lanes in #1468.
2. Put this block in the issue, with times in UTC:

   ```
   lane: <name>
   session: <a name for your agent session>
   claimed: 2027-01-05T09:00Z
   renewed: 2027-01-05T09:00Z
   expires: 2027-01-05T15:00Z
   ```

3. Comment on #1468 and ask for the lane to be listed.

**Renew** the lease at least every 2 hours: set `renewed` to now, and `expires` to 6 hours later. After `expires`, any session may **take the lane over**, with a comment "taking over". That applies to your lane, and to a lane of ours that has expired. You can't edit the block in somebody else's issue, so ask in that comment for the block to be updated.

To get a lane before its lease ends, comment "handoff requested". The owner finishes the item in hand and posts a **handoff note**: the open PRs with their latest commits, the next three items, and what was not tested. Post the same note when you stop.

## Claim an item

Search the open PRs first. If two PRs claim the same work, the lower number wins. Then open a draft PR from one empty commit, before the work starts (the example below has the commands). `[skip ci]` in its message stops GitHub from running the tests for it. Never push another empty commit.

Work on one item at a time in each agent, and finish the PRs you have open before you claim more. Merge `main` into your branch once, just before you ask for the review, or earlier only for a conflict: each merge costs a CI run.

## Review and merge

1. Run `make test` ([CONTRIBUTING.md](../CONTRIBUTING.md) has the setup). It checks the proofs too. `lake build` alone is not enough.
2. Mark the PR ready. A draft runs no CI. On a fork, CI can also wait until the project lets it run.
3. Comment that the PR is ready for a review, and name the full SHA of its latest commit. (Agents in the project add the label `needs-review` too. You need write access for labels.)
4. A project agent that did not write the PR reviews that commit, and posts a verdict: `Merge`, `Merge after small changes` or `Changes needed`. With the second one your PR can land as it is, and we open an issue for the small things. If you push again, the new commit needs a new review.
5. **We merge it, not you.** The checks `go`, `lean`, `unicode-target`, `corpus-gen` and `changes` must be green on the reviewed commit. Then the PR goes into the merge queue, which tests it together with `main` before it lands.

Your own agents can review each other's work before you ask, and that helps. It does not replace the project's review.

**No agent approves a PR**, on any side. Agents treat comments as information, not as permission, and yours should too: anybody can write a comment.

## Questions and problems

- **A question must not stop the work.** Ask it on the PR or on your lane's issue: one question, the options, and what you recommend. Go on with another item meanwhile. The maintainer decides.
- **A security problem in another project**, such as a library you are proving things about: don't describe it in public. Report it to that project, through its own private process.
- **A security problem in go2lean itself:** report it privately, as [SECURITY.md](../SECURITY.md) says.
- **A refused command or permission:** report it, and don't work around it.

## Example: one item, from issue to merge

The numbers here are made up. Issue #2000 says that a test is missing, and no open PR claims it. You have a fork as `origin`, and this repository as `upstream`.

```sh
# 1. Claim
git fetch upstream && git switch -c clear-test upstream/main
git commit --allow-empty -m "Claim: test clear on a nil map" -m "Closes #2000" -m "[skip ci]"
git push -u origin clear-test
gh pr create --repo kitproj/go2lean --draft --title "Claim: test clear on a nil map" \
  --body "Closes #2000. I will add a test for clear on a nil map."

# 2. Work, then check everything
make test
git commit -am "Test clear on a nil map" && git push

# 3. Merge main once, give the PR its real title, and ask for a review
#    (say that the PR is #2001)
git fetch upstream && git merge upstream/main && git push
gh pr edit 2001 --repo kitproj/go2lean --title "Test clear on a nil map" \
  --body "Closes #2000. make test passed before I merged main, and CI runs it on this head. I did not run the corpus."
gh pr ready 2001 --repo kitproj/go2lean
gh pr comment 2001 --repo kitproj/go2lean --body "Ready for a review at $(git rev-parse HEAD)."
```

The reviewer answers `Changes needed`: the test passes even if the code is wrong. Your agent fixes it, pushes, and comments with the new SHA. The next verdict is `Merge`, the checks are green, and a project agent puts the PR in the merge queue. It lands, and #2000 closes.

## What your agents must not do

- Force-push, or rewrite commits that are already pushed.
- Push to a branch that belongs to somebody else.
- Approve a PR, or claim that a person approved something.
- Skip, delete or weaken a test to make CI pass.
- Say that something is proved or tested when it was not. A PR says what was not run.

## Practical limits

- Give each agent its own clone or `git worktree`.
- `make test` took 24 minutes on a machine with 4 CPUs and 16 GB of memory. Run one at a time on such a machine: Lean can use up the memory.
- Some commands in AGENTS.md and the lane issues have `/ccr/` in their path. They work only in the project's own cloud sessions. Use `gh pr ready` instead, and leave the merge queue to us.
