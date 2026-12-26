# Kernel axiom audit

Lean reported dependencies for 7 distinct declarations in 7 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SympRank6.Paper.proposition_A_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SympRank6.Paper.theorem_E_open_subgroup_transport` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SympRank6.Paper.theorem_E_part_2b_inertia` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SympRank6.Paper.theorem_E_part_3_residual` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SympRank6.Paper.theorem_E_parts_1_and_2` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SympRank6.Paper.theorem_F` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SympRank6.Paper.theorem_G` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
