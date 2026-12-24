# Thermoelectric Materials Set an Exact Efficiency Limit That No Device Design Can Beat: Lean 4 proofs

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_thermoelectric-materials-exact-efficiency-limit/

<!-- LIVE-LINKS-START -->
<!-- LIVE-LINKS-END -->

Checked with lake comparator and nanoda.

Theorem numbers as in version 1 of the paper.

This folder proves all numbered results of the paper in Lean 4. They say how much heat devices made of a given list of thermoelectric materials can turn into work, and how little work they need to pump heat, whatever their shape.

**Proved:**

- **Theorems 1 and 3** (the law, with an exact formula for the losses), for devices in three dimensions, steady or periodic: for finitely many pieces of material with smooth fields, also with side connections, and for weak periodic states.
- **Corollaries 1 to 4** (generators; refrigerators and heat pumps, for `b` bounded between the two temperatures; cooling with heat alone; work from a cooling stream), for all devices of Theorems 1 to 3 and Proposition 2.
- **Theorem 2** (the converse), for a finite list with Lipschitz coefficients, the second law in the strict form, and bounded `b`. For isotropic materials without a magnetic field it is also proved under the conditions of the abstract.
- **Corollary 5** (the limits are exact), for a list as in Theorem 2, with `b` bounded where heat is pumped.
- **Propositions 1 and 2** (the rate `C/k²` for couples; switches, heat supplied inside, heat exchange at a distance, motion and friction) and **Lemmas 1 to 9**.

**Assumed:** nothing but Lean's three axioms `propext`, `Classical.choice` and `Quot.sound`. No theorem has a step of the paper or a result of others as a hypothesis. The chain rule for weak derivatives comes in part from another library. It is proved there and included here (see `NOTICE`).

**Not in Lean:**

- The numbers for measured materials (Section 7), among them the 23.3 and 13.1 percent of the abstract, and the numerical tests (Section 8).
- The devices outside the assumptions, and transport that is not linear (Section 9).
- That the power is the sum of potential times current over the terminals, and the step from the condition on the circuits to the currents at each temperature (Section 2). Contacts, wires, loads and side connections are not objects of their own in Lean.
- The remarks of the paper without a number, among them those of Appendix A on open streams, stored charge, several currents, and two temperatures at one place.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements and the definitions and lists all that is not formalized. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit).

`RegistryChallenge.lean` is the one file with open proofs. It states the compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 38 distinct declarations across 30 mapped rows (6 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has 89 files with about 25,000 lines. The first build takes about five minutes on 24 processors.

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the compared theorems, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE. The files in `MaterialSecondLaw/External/` are by other authors under the same license, see `NOTICE` in the main folder.
