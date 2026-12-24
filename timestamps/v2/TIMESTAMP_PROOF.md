# Cryptographic Timestamp Proof — paper_thermoelectric-materials-exact-efficiency-limit (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_thermoelectric-materials-exact-efficiency-limit (v2)`
- **Proof Package Generated:** `2026-12-24 10:50:34 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `cc0acd079188325e491a9e42ca547f4c12124841ee2da422d1dfc78d2bb8313d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 10:50:28 UTC** (signed by DigiCert, serial `0x7742FDCD66061516712A3C4C9ADE6803`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 10:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `thermoelectric_materials_exact_efficiency_limit_v2.pdf` | 643,117 | `e83732031629e34b8dc1e625bda6f8be76831d33332d72f90fe4725585f84cea` |
| `thermoelectric_materials_exact_efficiency_limit_v2.tex` | 109,976 | `97a30c84b2694d6ed0493667bef7d6fdef6cdcc7cd308f1d1511e3ade1e0402a` |
| `thermoelectric_materials_exact_efficiency_limit_v2_source.zip` | 134,486 | `042a891059ed8d872125bb6a3aea30155993e35eecf68c28a98f5b1bc5711120` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `cc0acd079188325e491a9e42ca547f4c12124841ee2da422d1dfc78d2bb8313d`) at **`2026-12-24 10:50:28 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `thermoelectric_materials_exact_efficiency_limit_v2.pdf.tsr` certifies `thermoelectric_materials_exact_efficiency_limit_v2.pdf` (SHA-256 `e83732031629e34b8dc1e625bda6f8be76831d33332d72f90fe4725585f84cea`) at **`2026-12-24 10:50:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `cc0acd079188325e491a9e42ca547f4c12124841ee2da422d1dfc78d2bb8313d`) — **Pending Bitcoin confirmation — submitted 2026-12-24 10:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `thermoelectric_materials_exact_efficiency_limit_v2.pdf.ots` certifies `thermoelectric_materials_exact_efficiency_limit_v2.pdf` (SHA-256 `e83732031629e34b8dc1e625bda6f8be76831d33332d72f90fe4725585f84cea`) — **Pending Bitcoin confirmation — submitted 2026-12-24 10:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25596837
- **GitHub:** https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25596837`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `thermoelectric_materials_exact_efficiency_limit_v2.pdf` and `thermoelectric_materials_exact_efficiency_limit_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
