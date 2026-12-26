<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000317](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000317&version=1).**

The formalized results are proved for the stated device classes, conditional on the named classical inputs and one step of this paper's own proof in Proposition 2(d) (Appendix A.3 step (1); scope restrictions and inputs listed below; zero custom Lean axioms; partial relative to the paper's full printed smooth-device breadth).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_thermoelectric-materials-exact-efficiency-limit/
<!-- LIVE-LINKS-END -->

# Thermoelectric Materials Set an Exact Efficiency Limit That No Device Design Can Beat: Lean 4 proofs

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_thermoelectric-materials-exact-efficiency-limit/


Checked with lake comparator and nanoda.

Theorem numbers as in version 1 of the paper.

This folder proves the numbered results of the paper in Lean 4 for the stated device classes (partial relative to the paper's full printed smooth-device breadth, and taking one step of the paper as an input in Proposition 2(d)). They say how much heat devices made of a given list of thermoelectric materials can turn into work, and how little work they need to pump heat, under the conditions named below.

**Proved:**

- **Theorems 1 and 3** (the law, with an exact formula for the losses), for devices in three dimensions, steady or periodic: for finitely many pieces of material with smooth fields, also with side connections, under the condition on the geometry named below, and for weak periodic states.
- **Corollaries 1 to 4** (generators; refrigerators and heat pumps, for `b` bounded between the two temperatures; cooling with heat alone; work from a cooling stream), for all devices of Theorems 1 to 3 and Proposition 2.
- **Theorem 2** (the converse), for a finite list with Lipschitz coefficients, the second law in the strict form, and bounded `b`. For isotropic materials without a magnetic field it is also proved under the conditions of the abstract.
- **Corollary 5** (the limits are exact), for a list as in Lemma 5, with `b` bounded where heat is pumped.
- **Propositions 1 and 2** (the rate `C/k²` for couples; switches, heat supplied inside, heat exchange at a distance, motion and friction) and **Lemmas 1 to 9**.

**Assumed:** both forms of Theorem 1 restrict to finitely many bounded pieces with C¹ field extensions across each piece's closure and assume the formula of Gauss and Green for each piece of the device, for all vector fields that are continuously differentiable near the closure of the piece. This is part of the definition of the outward normal (`IsOutwardNormal`), and `law_for_devices` and Corollaries 1 to 4 have the same condition for smooth devices. For bounded Lipschitz domains, as in the paper, it is the classical theorem. To establish it for concrete domains is outside the compared theorems. A weak state is given with its surface temperature, the trace of its temperature. That every state has a trace is the classical trace theorem, which is not proved here either. For Proposition 2(d) (and the moving branch of `law_for_devices` and Corollaries 1 to 4), each moving body is assumed to satisfy the weak energy balance in particle coordinates, with the material derivative of the test function and surface heat measured per initial area; the passage in Appendix A.3 step (1) is not proved here. No other step of the paper and no other result of others is a hypothesis, and the proofs use only Lean's three standard axioms. The chain rule for weak derivatives comes in part from another library. It is proved there and included here (see `NOTICE`).

**Not in Lean:**

- That a concrete domain fulfils the formula of Gauss and Green, and that every weak state has a trace.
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

Every statement uses only Lean's three standard axioms. To print them for the compared theorems, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE. The files in `MaterialSecondLaw/External/` are by other authors under the same license, see `NOTICE` in the main folder.
