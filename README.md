# Mazya43 packed certificate — remote compatibility check

Private verification of the 105 audited finite-polynomial certificate
declarations from commit 3bdc4455565417fdad84c1e3f4faa4cee0bf80b9.
The original packed Lean sources, generated certificate ZIP and audit script
are unchanged. The included Fourier bridge has the one compatibility
correction that passed GitHub run 52466050601.

Target Lean 4.33.1; Mathlib revision
0df444a360eaa60ab8c11dca51a86af692955474.

Run via GitHub Actions (private repository). The workflow downloads the
pinned dependencies, verifies the source hashes, extracts only the eight
expected generated files in a temporary runner directory, compiles the
modules and audits the 105 declarations. It performs no Prove2Me submissions.

This is not yet a complete PDE disproof: the finite polynomial data must
still be related to the actual real certificate functions and their integral,
and the localization and differential-operator bridges remain outstanding.
