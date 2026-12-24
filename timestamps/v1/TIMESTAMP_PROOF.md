# Cryptographic Timestamp Proof — paper_thermoelectric-materials-exact-efficiency-limit (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_thermoelectric-materials-exact-efficiency-limit (v1)`
- **Proof Package Generated:** `2026-12-24 04:00:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `16876f1d2cb3e0517688341bcc1bde2329f972bc829138401ad4cc42fd69e65f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:00:12 UTC** (signed by DigiCert, serial `0xB7153B687C8728E202419C4A1A9C139E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 04:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `thermoelectric_materials_exact_efficiency_limit_v1.pdf` | 618,959 | `bdad78a4267591f1ba623246c1ff4a3e888a1a48e085e24150130fcd7e6b6f84` |
| `thermoelectric_materials_exact_efficiency_limit_v1.tex` | 109,535 | `a03d38415938af33c228b498aeede235f4c15cd1e9aeda239e64b7ed58031d88` |
| `thermoelectric_materials_exact_efficiency_limit_v1_source.zip` | 134,386 | `ea71a243a42a2bcf75e2f90aa498a65276dcd0eaee180992ca9bcece07d0d349` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `16876f1d2cb3e0517688341bcc1bde2329f972bc829138401ad4cc42fd69e65f`) at **`2026-12-24 04:00:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `thermoelectric_materials_exact_efficiency_limit_v1.pdf.tsr` certifies `thermoelectric_materials_exact_efficiency_limit_v1.pdf` (SHA-256 `bdad78a4267591f1ba623246c1ff4a3e888a1a48e085e24150130fcd7e6b6f84`) at **`2026-12-24 04:00:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `16876f1d2cb3e0517688341bcc1bde2329f972bc829138401ad4cc42fd69e65f`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `thermoelectric_materials_exact_efficiency_limit_v1.pdf.ots` certifies `thermoelectric_materials_exact_efficiency_limit_v1.pdf` (SHA-256 `bdad78a4267591f1ba623246c1ff4a3e888a1a48e085e24150130fcd7e6b6f84`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25587461
- **GitHub:** https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit/tree/v1
- **Wayback Machine** (`https://zenodo.org/records/25587461`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error _ssl.c:984: The handshake operation timed out>))
- **Software Heritage** (`https://github.com/david44hello/paper_thermoelectric-materials-exact-efficiency-limit`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_thermoelectric-materials-exact-efficiency-limit (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `thermoelectric_materials_exact_efficiency_limit_v1.pdf` and `thermoelectric_materials_exact_efficiency_limit_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
