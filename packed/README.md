# Kernel-audited packed Fourier certificate for Maz'ya Problem 43

Companion to Rafik Zeraoulia, *A Computer-Assisted Counterexample to a Sharp
Lp-Dissipativity Conjecture for the Three-Dimensional Lamé Operator*,
Integral Equations and Operator Theory 98:52 (2026),
DOI: [10.1007/s00020-026-02874-6](https://doi.org/10.1007/s00020-026-02874-6).

## Scope — partial formalization, not yet a complete PDE disproof

This milestone kernel-checks the finite integer-polynomial certificate itself,
not merely rational constants supplied as hypotheses or the output of Python.
The existing analytic modules separately verify the actual trigonometric
field's gradient and divergence energies, the dual bound, and the conditional
periodic defect inequality. Connecting these two formal developments remains
necessary.

### What is proved

* All eight exact complex-integer constant coefficients for the four deposited
  fields G1, G2, G3 and H.
* Bounds on the absolute coefficient sums and exact evaluation of their compact
  signed coefficient trees. The generated source incorporates the original
  NPZ coefficients and separately generated integer-scaled weight coefficients.
* A general theorem justifying centered radix decoding under a coefficient
  bound; a radix-49 frequency collision theorem; and general integer polynomial
  convolution identities.
* The support validation of the coefficient trees and the two-/three-frequency
  zero-mode/index equivalences (FrequencyBridge).
* The exact rational lower value from the finite weighted polynomial products:
  L = 364124663688583479446684197 / 48318382080000000000000000.
* L - 9E/8 = 733373630214865046684197 / 48318382080000000000000000,
  where E = 83564077 / 12500000, and E - (8/9)L < 0.

The main statement in PackedPolynomial.lean is
`Mazya43PolynomialCertificate.polynomial_defect_negative`. It is a theorem
about the explicit finite polynomial data and the rational energy, not yet
about the original differential operator.

### Approach

Frequencies in the cube of radius 22 are shifted to nonnegative exponents
using kx + 49*ky + 49^2*kz. Each finite Gaussian-integer polynomial is packed
into a signed arbitrary-precision integer pair with radix 2^80 (G fields)
or 2^136 (H). Under the proved coefficient bound, centered digit extraction
gives the exact integer polynomial coefficient. The compact coefficient
trees, their packed evaluations and calculated bounds are kernel checked
using `decide +kernel`, not `native_decide` or untrusted external results.
The generated Lean source is compressed in generated_sources.zip for
repository size and is extracted into a temporary build directory by the
audit script; it contains no binary proof cache or precompiled .olean files.

### Reproduce

With Python 3 and Elan installed, run from the root of this repository:

```sh
cd analytic
lake exe cache get
cd ..
python packed/verify_packed.py
```

Pinned Lean: 4.37.0-rc1; mathlib is pinned by analytic/lake-manifest.json.
The script compiles and audits the source, rejecting missing theorem reports,
nonzero exit status, and any axiom other than propext, Classical.choice,
Quot.sound. It uses a temporary directory for generated files.

There are 105 additional audited declarations (68 axiom-free integer
computations and support/bound checks, 37 using only standard Lean axioms).
The earlier root and analytic audits cover 55 declarations; total 160 across
the three audit sets. This is not a count of independent mathematical results.

Regeneration (optional, Python with NumPy): extract the original archive
at the repository root, then run
`python packed/generate_packed.py PATH_TO_EXTRACTED_PACKAGE OUTPUT_DIRECTORY`.
The original certificate digest is checked:
ee4faf41ff53d3d87ac00da6e7cc814051c0f7aaa38ce90d9134a8ee26b84d16.
The generator reproduces the eight generated Lean files; these can be
compared directly to the contents of generated_sources.zip. The digest and
data provenance are checked externally, not proved by Lean. Original
certificate data and verifier licensing are provided in the deposited archive.
The new formalization is AI-assisted.

### Remaining proof obligations

1. Prove that the explicit integer-scaled weight polynomials really are the
   Fourier coefficients of the analytic weights r², n, m and r⁴; define the
   four real trigonometric certificate functions, prove conjugate symmetry,
   and use the support/zero-mode theorem and FourierBridge to equate their
   actual integrated dual bound with polynomialLower. This will remove
   the remaining certificate-integral hypothesis of the periodic theorem.
2. Complete the derivative identities, construction of a smooth flat cutoff,
   the boundary-layer estimates and periodic tiling argument for a compactly
   supported negative integral.
3. Define the Lamé operator and Lp-dissipativity on general nonempty open
   subsets of R³, prove integration by parts, support-preserving
   rescaling/translation, and derive the final negated dissipativity theorem.

The paper and its exact executable certificate are separate from this
ongoing formalization. No complete kernel-verified disproof is claimed.
