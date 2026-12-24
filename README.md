# Thermoelectric Materials Set an Exact Efficiency Limit That No Device Design Can Beat

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/XQBHB.ZZDQV  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25587461  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25587460

## Abstract

Clausius's inequality limits what any engine or refrigerator can do, but it does not know the material of the machine. Solid-state heat engines and coolers stay far below it. Sharper limits are known only in special cases, such as steady thermocouples described by one coordinate, and gains from composites, magnetic fields and pulses have been reported. We prove the exact law. For a given list of materials, leads and contacts included, the heat that a device takes in, weighted with an explicit function of temperature, never sums to a positive value over a cycle. This holds in three dimensions for every device with local transport that stores energy only as heat and does only electric work: for any shape and composition, any number of reservoirs, steady or pulsed, and in a magnetic field. For isotropic materials without a magnetic field, the best pair at each temperature sets the weight, so the figure of merit engineers use for two legs limits everything built from them. For them the law is also sufficient, if the list is finite, the properties are smooth and the Seebeck coefficients never all equal: with ideal contacts, cascades of couples approach every exchange of heat with finitely many reservoirs that it allows. This gives exact limits of generators, coolers, heat-driven coolers and waste-heat recovery, and a formula that locates every loss. We evaluate the law for about 14,700 measured samples, each taken as isotropic and used at temperatures where its data pass our checks. If these data are right, without a magnetic field no such device made of them can turn more than 23.3 percent of the heat into work between 300 and 800 K, where Carnot allows 62.5 percent, or more than 13.1 percent of the heat of an exhaust stream of constant heat capacity that cools from 800 to 300 K, whose exergy is 41 percent. Better design can only approach these limits; to pass them takes better materials.

## Contents

- `paper/thermoelectric_materials_exact_efficiency_limit_v1.pdf`: the paper (v1, 24 pages).
- `paper/thermoelectric_materials_exact_efficiency_limit_v1.tex`: its LaTeX source.
- `paper/figures/material_limits.pdf, paper/figures/simulations.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:00:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
