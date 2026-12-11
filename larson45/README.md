# Larson’s Question 4.5: paper and Lean verification

The paper gives an affirmative answer to Question 4.5 of Larson (1987) under the local hypothesis `2^ℵ₁ = ℵ₂`. It does not settle all of Erdős Problem #601.

- [Revised paper (PDF)](larson45-revised.pdf) and [LaTeX source](larson45-revised.tex)
- [Complete Lean audit ZIP](Erdos601-Larson45-Lean-Audit-fixed.zip)
- [Build instructions and unpacked project](Erdos601-Larson45/README.md)
- [Main Lean theorem](Erdos601-Larson45/Erdos601Larson45.lean) and [verification logs](Erdos601-Larson45/verification-logs)

The audited declaration is `Erdos601.Larson45.larson_question_4_5`. Its axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.

ZIP SHA-256: `1791b416df14eaeb0b873f0ee6a47904a29b2286705d62688f3b7da108438b8d`.

Source question: [Jean A. Larson, *A GCH Example of an Ordinal Graph with no Infinite Path*, Question 4.5, p. 392](https://doi.org/10.1090/S0002-9947-1987-0896028-6).
