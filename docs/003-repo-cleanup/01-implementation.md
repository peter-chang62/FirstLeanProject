# 01 Implementation

## Changes

- Deleted `Main.lean` and `Untitled.lean`. The latter only imported `Untitled/Basic.lean`, which git now ignores.
- Renamed `Untitled/` to `scratch/`. The file inside is byte-for-byte unchanged.
- Removed the `untitled` executable and the `Untitled` library from `lakefile.toml`.
- Added `/scratch/` to `.gitignore`.
- Updated `CLAUDE.md` and [001](../001-pythagorean-proof/README.md) to match.
- Ran `git init` and made the first commit.

The package is still named `Untitled` in `lakefile.toml`; renaming it was not requested.

## Checks

- `lake build` and `lake test` pass, with only the expected `module` warnings.
- `lake env lean scratch/Basic.lean` still checks the scratch file.
- The scratch file is not in git, so git keeps no history or backup of it.
