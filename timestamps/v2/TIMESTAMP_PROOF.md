# Cryptographic Timestamp Proof — paper_rank6-symplectic-member-strong-irreducibility (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_rank6-symplectic-member-strong-irreducibility (v2)`
- **Proof Package Generated:** `2026-12-27 09:40:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f94806f527cc97d426aca3112bef5b5aabcd5b028454b798f067552d47fd8d48`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 09:40:26 UTC** (signed by DigiCert, serial `0x11D23CA51F79695FA66A302225AE812A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 09:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rank6_symplectic_member_strong_irreducibility_v2.pdf` | 534,192 | `a3f565a285a3550f3e9f6b43ead8d905252c32a7f8becd084f2d2c1c8f6d9fa7` |
| `rank6_symplectic_member_strong_irreducibility_v2.tex` | 102,025 | `63c98ed33f837870e33c4df8fe35f6eb3d9d53708c5b1ba14e5fcda731dfdea9` |
| `rank6_symplectic_member_strong_irreducibility_v2_source.zip` | 32,951 | `c2bb7451987c26e5e3b7f75762237ed9146d6ef69e89b2f15cfbeac4c0c252df` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f94806f527cc97d426aca3112bef5b5aabcd5b028454b798f067552d47fd8d48`) at **`2026-12-27 09:40:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rank6_symplectic_member_strong_irreducibility_v2.pdf.tsr` certifies `rank6_symplectic_member_strong_irreducibility_v2.pdf` (SHA-256 `a3f565a285a3550f3e9f6b43ead8d905252c32a7f8becd084f2d2c1c8f6d9fa7`) at **`2026-12-27 09:40:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f94806f527cc97d426aca3112bef5b5aabcd5b028454b798f067552d47fd8d48`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `rank6_symplectic_member_strong_irreducibility_v2.pdf.ots` certifies `rank6_symplectic_member_strong_irreducibility_v2.pdf` (SHA-256 `a3f565a285a3550f3e9f6b43ead8d905252c32a7f8becd084f2d2c1c8f6d9fa7`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25680613
- **GitHub:** https://github.com/david44hello/paper_rank6-symplectic-member-strong-irreducibility/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25680613`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_rank6-symplectic-member-strong-irreducibility/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_rank6-symplectic-member-strong-irreducibility`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rank6_symplectic_member_strong_irreducibility_v2.pdf` and `rank6_symplectic_member_strong_irreducibility_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
