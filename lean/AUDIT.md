# Kernel axiom audit

Lean reported dependencies for 38 distinct declarations in 30 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MaterialSecondLaw.Block.fields_continuous` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.Block.grad_temperature` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.Block.solves_in_space` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.corollary_1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.corollary_2` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.corollary_3` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.corollary_4` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.corollary_5_generator` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.corollary_5_heat_driven` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.corollary_5_heat_pump` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.corollary_5_refrigerator` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.corollary_5_stream` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.exists_composite` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.exists_joined` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.exists_moving` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.exists_weak` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.law_for_cascades` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.law_for_devices` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.lemma_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.lemma_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.lemma_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.lemma_4` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.lemma_5` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.lemma_6` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.lemma_7` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.lemma_8` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.lemma_9` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.proposition_1` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.proposition_2` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.proposition_2_motion` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.theorem_1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.theorem_1_side_connected` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.theorem_2` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.theorem_2_isotropic` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.theorem_3` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.twoMaterials_compact` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.twoMaterials_couple` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MaterialSecondLaw.twoMaterials_lipschitz` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
