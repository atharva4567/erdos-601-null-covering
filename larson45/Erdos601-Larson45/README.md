# Erdős #601 Lean audit project

This snapshot includes the local Lean research modules and the exact source for the affirmative answer to Jean Larson's 1987 Question 4.5.

Final declaration: Erdos601.Larson45.larson_question_4_5. From 2^ℵ₁ = ℵ₂ it proves there is an ordinal α with ω₂^(ω₁+2) < α < ω₃ and the stated graph partition property. This does not resolve all of Erdős #601 or the separate CH question.

## Build and audit

Install Git and elan, unzip, and run in this directory:

    lake exe cache get
    lake build
    lake env lean -DwarningAsError=true Erdos601Larson45.lean

The project pins Lean 4.33.1 and the exact Mathlib revision. All local source imports are included; Lake obtains external dependencies from GitHub. Compiled caches and Git metadata are not distributed. The default build is the full local import closure of the Larson theorem. Other research modules can be built separately with lake build Erdos601Research; they are not part of the fresh audit.

The final axiom list must be exactly propext, Classical.choice, Quot.sound. verification-logs/larson45-fresh-project-build.log records the fresh source rebuild of the seven local proof modules. Historical logs describe earlier source snapshots and redact machine-specific home paths. SHA256SUMS identifies included Lean sources; do not apply a historical log to a file whose hash changed.

Source question: Jean A. Larson, A GCH Example of an Ordinal Graph with no Infinite Path, Trans. Amer. Math. Soc. 303 (1987), 383–393, Question 4.5, p. 392. DOI: 10.1090/S0002-9947-1987-0896028-6.

## Packaging fixes (2026-12-11)

- `lake-manifest.json`: the root package name is now `"«erdos601-audit»"`, matching the lakefile. The previous value made Lake reject the manifest before building.
- `SHA256SUMS` now uses LF line endings, so `sha256sum -c SHA256SUMS` works.

No Lean source changed. Every hash in `SHA256SUMS` is the same as before. `verification-logs/larson45-readme-lake-build.log` records `lake build` and the `lake env lean` check passing with these fixes.
