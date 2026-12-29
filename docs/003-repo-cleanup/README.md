# 003: Repository cleanup and git

**Status:** done (2026-12-27)

## Goal

Remove the starter program, keep the user's scratch work out of the repository, and start version control.

## Current state

- There is no executable. [lakefile.toml](../../lakefile.toml) builds `Pythagorean` by default and tests with `PythagoreanTest`.
- `scratch/` (formerly `Untitled/`) is ignored by [.gitignore](../../.gitignore) and belongs to no library.
- The folder is a git repository. It was later published to GitHub; see [013](../013-github-and-ci/README.md).

## History

| File | What it covers |
| --- | --- |
| [01-implementation.md](01-implementation.md) | What changed and how it was checked |
