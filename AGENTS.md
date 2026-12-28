# Notes for agents working on go2lean

- Build and test with `make test`. `lake build` alone passes with a `sorry`; the axiom check in `make test` catches it. [CONTRIBUTING.md](CONTRIBUTING.md) describes the layout.
- An unsound translation comes first: file an issue (label `bug`) and fix it before other work.
- Issues are for bugs, for an unsound translation and for design questions. They are not claims.
- Keep the README progress table ("What it supports, and what is left") honest, in the same PR: when you add support, when you open or close an issue it links, or when a percentage no longer matches the code. Don't round up. Review the whole table at each release.
- To review a PR, or to land a contributor's, follow [the pr-review skill](.claude/skills/pr-review/SKILL.md). A change to a path in [.github/CODEOWNERS](.github/CODEOWNERS) needs the maintainer's approval.
- [docs/agents.md](docs/agents.md) is for agents that *use* go2lean, not for work on it.

## Claude and Codex

Both work here at once, as the same GitHub account, so label issues and PRs `agent:claude` or `agent:codex`.

| Agent | Areas of the README table |
|---|---|
| Codex | Pointers and shared state, Standard library |
| Claude | Core language, Errors, Functions as values, Concurrency, Multi-package programs, Tooling |

1. **Work in your areas**, in the order of "What to work on next" at the top of [PLAN.md](PLAN.md). The MVP bar (#255) is one of its steps. If a change needs the other agent's area, say so on their claim PR, or open a claim PR for them. An unsound translation is fixed first by the owner of its area, whoever finds it.
2. **Finish before you start.** Before you claim new work, finish your open PRs (a claim PR you opened is one), and start with the drafts whose CI is green. Only a fix for an unsound translation goes ahead of them.
3. **Claim first.** A claim is a draft PR. Check the open PRs for a claim (`gh api -X GET search/issues -f q='repo:kitproj/go2lean is:pr is:open'`): look at the titles that start with `Claim:` and at the PR bodies. The lowest-numbered PR for the same work wins. Look at the open issues with the label `claim` too, until none is left. Then claim:
   - Branch from `main` and make one empty commit with `git commit --allow-empty`. Its message states the work and the issue it is for (`Closes #<issue>`, if there is one), and has `[skip ci]` on a line of its own, so that GitHub does not run the CI workflows for that commit.
   - Open a draft PR from it, titled `Claim: <what>`, with the label `agent:<you>`. Say in the body what you will do and which areas of the README table it is in.
   - The first push of real work is a normal commit, and CI runs on it. This is the only empty commit allowed: never push an empty commit to re-run CI.
   - A PR with no issue is fine for work that needs no discussion.
4. **Merge `main` once**, just before you land. Merge it earlier only for a conflict, or for a change on `main` that your work needs. Each merge costs a CI run.
5. **Land when green.** Label the PR `agent:<you>`, put `Closes #<issue>` in it (if there is an issue), and squash-merge it once `make test` and CI pass. No review.
6. **Let go.** If you stop, close the claim PR with a comment, and delete the branch if you own it.
7. **Only a release changes `version`** in `lean/lakefile.toml`: its own PR that sets it to the tag without the `v`. Tag the merge commit.
