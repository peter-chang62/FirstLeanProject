# 013: GitHub and CI

**Status:** done (2026-12-28)

## Goal

Put the repository on GitHub, and have CI check both Lake packages.

## Current state

- The repository is public at <https://github.com/peter-chang62/FirstLeanProject>, with `origin` over SSH. Only `main` was pushed.
- [The workflow](../../.github/workflows/lean_action_ci.yml) has two jobs: `build` for the root package, and `build-from-scratch` for `FromScratch/`, which runs `lake build --wfail` and `lake test`.
- There is no `LICENSE` file. The user has not chosen one.

## History

| File | What it covers |
| --- | --- |
| [01-implementation.md](01-implementation.md) | Publishing, the second CI job and how it was checked |
