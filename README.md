# One Symplectic Member Forces Strong Irreducibility at Almost Every Prime in Rank Six

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/LKAOT.VNLDZ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25680613  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25327808

## Abstract

Let F be a number field and consider a six-dimensional compatible system of Galois representations of G_F. If one member has connected derived action the standard representation of Sp₆, I prove that the members above a set of rational primes of natural density one are strongly irreducible. The same holds for SO₆ when one regular cubic attached to the system is irreducible, which is automatic in several natural cases. Regular weak compatibility then also gives residual irreducibility on G_{F(ζ_ℓ)} for a set of primes ℓ of Dirichlet density one. If one member has connected derived action SL₂ ⊗ SO₃, a spinor test gives a dichotomy: either all but finitely many members are strongly irreducible, or the completely split primes admitting even one irreducible member have upper Dirichlet density zero. Over an imaginary quadratic field the first alternative always holds. Its proof uses a two-prime potential automorphy argument, which also shows that the planes and triples of a rank-five cuspidal representation with partition 2 + 3 over an imaginary quadratic field form regular weakly compatible systems, with pure and potentially automorphic planes.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_rank6-symplectic-member-strong-irreducibility/tree/main/lean

## Contents

- `paper/rank6_symplectic_member_strong_irreducibility_v2.pdf`: the paper (v2, 22 pages).
- `paper/rank6_symplectic_member_strong_irreducibility_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:40:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981823** (`2026-12-27 10:32:24 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
