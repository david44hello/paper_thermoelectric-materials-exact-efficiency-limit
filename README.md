# Thermoelectric Materials Set an Exact Efficiency Limit That No Device Design Can Beat

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/XQBHB.ZZDQV  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25596837  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25587460

## Abstract

Clausius's inequality limits what any engine or refrigerator can do, but it does not know the material of the machine. Solid-state heat engines and coolers stay far below it. Sharper limits are known only in special cases, such as steady thermocouples described by one coordinate, and gains from composites, magnetic fields and pulses have been reported. We prove the exact law. For a given list of materials, leads and contacts included, the heat that a device takes in, weighted with an explicit function of temperature, never sums to a positive value over a cycle. This holds in three dimensions for every device with local transport that stores energy only as heat and does only electric work: for any shape and composition, any number of reservoirs, steady or pulsed, and in a magnetic field. For isotropic materials without a magnetic field, the best pair at each temperature sets the weight, so the figure of merit engineers use for two legs limits everything built from them. For them the law is also sufficient, if the list is finite, the properties are smooth and the Seebeck coefficients never all equal: with ideal contacts, cascades of couples approach every exchange of heat with finitely many reservoirs that it allows. This gives exact limits of generators, coolers, heat-driven coolers and waste-heat recovery, and a formula that locates every loss. We evaluate the law for about 14,700 measured samples, each taken as isotropic and used at temperatures where its data pass our checks. If these data are right, without a magnetic field no such device made of them can turn more than 23.3 percent of the heat into work between 300 and 800 K, where Carnot allows 62.5 percent, or more than 13.1 percent of the heat of an exhaust stream of constant heat capacity that cools from 800 to 300 K, whose exergy is 41 percent. Better design can only approach these limits; to pass them takes better materials.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). The formalization covers the numbered results of the paper (Theorems 1 to 3, Lemmas 1 to 9, Corollaries 1 to 5 and Propositions 1 and 2) for the stated device classes, with one step of the paper taken as an input in Proposition 2(d) and narrower smooth-device hypotheses than the paper's widest wording (so formal coverage is partial relative to the paper's full printed breadth). For smooth devices (Theorem 1 and its side-connected form), Lean restricts to finitely many bounded pieces with C¹ field extensions across each piece's closure and assumes the formula of Gauss and Green for each piece (which for bounded Lipschitz domains is the classical theorem, not proved in Lean for concrete domains). In the same way a weak periodic state is given with its surface temperature, the trace of its temperature, which exists by the classical trace theorem. For Proposition 2(d) (and the moving-body branch of `law_for_devices` and Corollaries 1 to 4), each moving body is assumed to satisfy the weak energy balance in particle coordinates, with the material derivative of the test function and surface heat measured per initial area; the passage in Appendix A.3 step (1) is not proved here. No other result of the literature is assumed. Corollaries 1 to 4 hold for all these stated device classes and for the cascades of Theorem 2. For isotropic materials without a magnetic field Theorem 2 is also proved under the conditions of the abstract. The contacts, wires, loads and side connections of the cascades are not objects of their own in Lean. Not formalized: the limits for measured materials (Section 7), among them the 23.3 and 13.1 percent of the abstract, the numerical tests (Section 8), the devices outside the assumptions and transport that is not linear (Section 9), that the power is the sum of potential times current over the terminals, the step from the condition on the circuits to the currents at each temperature (Section 2), and the remarks without a number, among them those of Appendix A on open streams, stored charge, several currents and two temperatures at one place.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000317&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_thermoelectric-materials-exact-efficiency-limit/

## Contents

- `paper/thermoelectric_materials_exact_efficiency_limit_v2.pdf`: the paper (v2, 24 pages).
- `paper/thermoelectric_materials_exact_efficiency_limit_v2.tex`: its LaTeX source.
- `paper/figures/material_limits.pdf, paper/figures/simulations.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:00:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 10:50:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981429** (`2026-12-24 10:57:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
