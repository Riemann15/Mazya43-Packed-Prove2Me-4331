import TreeMath
import PackedCertificate
import WitnessG1
import WitnessG2
import WitnessG3
import WitnessH

open Mazya43Packed Mazya43TreeMath
namespace Mazya43PolynomialCertificate

theorem G1_linear_polynomial :
    pcoeff (gmul (pairPoly G1.linearWeightRe G1.linearWeightIm) (pairPoly G1.certificateRe G1.certificateIm)) (index 24) = ⟨84895406438712, 0⟩ := by
  have h := product_tree_exact 80 24 G1.linearWeightRe G1.linearWeightIm G1.certificateRe G1.certificateIm (by decide) (by
    rw [G1.linearWeight_bound, G1.certificate_bound]
    decide +kernel)
  rw [h, G1.linearWeightRe_packs, G1.linearWeightIm_packs, G1.certificateRe_packs, G1.certificateIm_packs]
  exact G1.linear_value
#print axioms G1_linear_polynomial

theorem G1_square_polynomial :
    pcoeff (gmul (pairPoly G1.squareWeightRe G1.squareWeightIm) (gmul (pairPoly G1.certificateRe G1.certificateIm) (pairPoly G1.certificateRe G1.certificateIm))) (index 46) = ⟨5563676034787614960, 0⟩ := by
  have h := square_tree_exact 80 46 G1.squareWeightRe G1.squareWeightIm G1.certificateRe G1.certificateIm (by decide) (by
    rw [G1.squareWeight_bound, G1.certificate_bound]
    decide +kernel)
  rw [h, G1.squareWeightRe_packs, G1.squareWeightIm_packs, G1.certificateRe_packs, G1.certificateIm_packs]
  exact G1.square_value
#print axioms G1_square_polynomial

theorem G2_linear_polynomial :
    pcoeff (gmul (pairPoly G2.linearWeightRe G2.linearWeightIm) (pairPoly G2.certificateRe G2.certificateIm)) (index 24) = ⟨114482641124080, 0⟩ := by
  have h := product_tree_exact 80 24 G2.linearWeightRe G2.linearWeightIm G2.certificateRe G2.certificateIm (by decide) (by
    rw [G2.linearWeight_bound, G2.certificate_bound]
    decide +kernel)
  rw [h, G2.linearWeightRe_packs, G2.linearWeightIm_packs, G2.certificateRe_packs, G2.certificateIm_packs]
  exact G2.linear_value
#print axioms G2_linear_polynomial

theorem G2_square_polynomial :
    pcoeff (gmul (pairPoly G2.squareWeightRe G2.squareWeightIm) (gmul (pairPoly G2.certificateRe G2.certificateIm) (pairPoly G2.certificateRe G2.certificateIm))) (index 46) = ⟨7503229239548936312, 0⟩ := by
  have h := square_tree_exact 80 46 G2.squareWeightRe G2.squareWeightIm G2.certificateRe G2.certificateIm (by decide) (by
    rw [G2.squareWeight_bound, G2.certificate_bound]
    decide +kernel)
  rw [h, G2.squareWeightRe_packs, G2.squareWeightIm_packs, G2.certificateRe_packs, G2.certificateIm_packs]
  exact G2.square_value
#print axioms G2_square_polynomial

theorem G3_linear_polynomial :
    pcoeff (gmul (pairPoly G3.linearWeightRe G3.linearWeightIm) (pairPoly G3.certificateRe G3.certificateIm)) (index 24) = ⟨114482641124080, 0⟩ := by
  have h := product_tree_exact 80 24 G3.linearWeightRe G3.linearWeightIm G3.certificateRe G3.certificateIm (by decide) (by
    rw [G3.linearWeight_bound, G3.certificate_bound]
    decide +kernel)
  rw [h, G3.linearWeightRe_packs, G3.linearWeightIm_packs, G3.certificateRe_packs, G3.certificateIm_packs]
  exact G3.linear_value
#print axioms G3_linear_polynomial

theorem G3_square_polynomial :
    pcoeff (gmul (pairPoly G3.squareWeightRe G3.squareWeightIm) (gmul (pairPoly G3.certificateRe G3.certificateIm) (pairPoly G3.certificateRe G3.certificateIm))) (index 46) = ⟨7503229239548936312, 0⟩ := by
  have h := square_tree_exact 80 46 G3.squareWeightRe G3.squareWeightIm G3.certificateRe G3.certificateIm (by decide) (by
    rw [G3.squareWeight_bound, G3.certificate_bound]
    decide +kernel)
  rw [h, G3.squareWeightRe_packs, G3.squareWeightIm_packs, G3.certificateRe_packs, G3.certificateIm_packs]
  exact G3.square_value
#print axioms G3_square_polynomial

theorem H_linear_polynomial :
    pcoeff (gmul (pairPoly H.linearWeightRe H.linearWeightIm) (pairPoly H.certificateRe H.certificateIm)) (index 25) = ⟨3964583250370304592, 0⟩ := by
  have h := product_tree_exact 136 25 H.linearWeightRe H.linearWeightIm H.certificateRe H.certificateIm (by decide) (by
    rw [H.linearWeight_bound, H.certificate_bound]
    decide +kernel)
  rw [h, H.linearWeightRe_packs, H.linearWeightIm_packs, H.certificateRe_packs, H.certificateIm_packs]
  exact H.linear_value
#print axioms H_linear_polynomial

theorem H_square_polynomial :
    pcoeff (gmul (pairPoly H.squareWeightRe H.squareWeightIm) (gmul (pairPoly H.certificateRe H.certificateIm) (pairPoly H.certificateRe H.certificateIm))) (index 48) = ⟨7883792194510265664317457816, 0⟩ := by
  have h := square_tree_exact 136 48 H.squareWeightRe H.squareWeightIm H.certificateRe H.certificateIm (by decide) (by
    rw [H.squareWeight_bound, H.certificate_bound]
    decide +kernel)
  rw [h, H.squareWeightRe_packs, H.squareWeightIm_packs, H.certificateRe_packs, H.certificateIm_packs]
  exact H.square_value
#print axioms H_square_polynomial

noncomputable def polynomialLower : Rat :=
  contribution (pcoeff (gmul (pairPoly G1.linearWeightRe G1.linearWeightIm) (pairPoly G1.certificateRe G1.certificateIm)) (index 24))
    (pcoeff (gmul (pairPoly G1.squareWeightRe G1.squareWeightIm) (gmul (pairPoly G1.certificateRe G1.certificateIm) (pairPoly G1.certificateRe G1.certificateIm))) (index 46)) 2 2 +
  contribution (pcoeff (gmul (pairPoly G2.linearWeightRe G2.linearWeightIm) (pairPoly G2.certificateRe G2.certificateIm)) (index 24))
    (pcoeff (gmul (pairPoly G2.squareWeightRe G2.squareWeightIm) (gmul (pairPoly G2.certificateRe G2.certificateIm) (pairPoly G2.certificateRe G2.certificateIm))) (index 46)) 2 2 +
  contribution (pcoeff (gmul (pairPoly G3.linearWeightRe G3.linearWeightIm) (pairPoly G3.certificateRe G3.certificateIm)) (index 24))
    (pcoeff (gmul (pairPoly G3.squareWeightRe G3.squareWeightIm) (gmul (pairPoly G3.certificateRe G3.certificateIm) (pairPoly G3.certificateRe G3.certificateIm))) (index 46)) 2 2 +
  contribution (pcoeff (gmul (pairPoly H.linearWeightRe H.linearWeightIm) (pairPoly H.certificateRe H.certificateIm)) (index 25))
    (pcoeff (gmul (pairPoly H.squareWeightRe H.squareWeightIm) (gmul (pairPoly H.certificateRe H.certificateIm) (pairPoly H.certificateRe H.certificateIm))) (index 48)) 3 4

theorem polynomial_lower_eq_packed : polynomialLower = packedLower := by
  unfold polynomialLower packedLower
  rw [G1_linear_polynomial, G1_square_polynomial, G2_linear_polynomial,
    G2_square_polynomial, G3_linear_polynomial, G3_square_polynomial,
    H_linear_polynomial, H_square_polynomial,
    G1.linear_value, G1.square_value, G2.linear_value, G2.square_value,
    G3.linear_value, G3.square_value, H.linear_value, H.square_value]

theorem polynomial_lower_exact :
    polynomialLower = 364124663688583479446684197 / 48318382080000000000000000 := by
  rw [polynomial_lower_eq_packed, packed_exact]

theorem polynomial_gap :
    polynomialLower - (9/8 : Rat) * (83564077/12500000) =
      733373630214865046684197 / 48318382080000000000000000 := by
  rw [polynomial_lower_eq_packed, packed_gap]

theorem polynomial_defect_negative :
    (83564077/12500000 : Rat) - (8/9)*polynomialLower < 0 := by
  rw [polynomial_lower_eq_packed]
  exact packed_negative

#print axioms polynomial_lower_eq_packed
#print axioms polynomial_lower_exact
#print axioms polynomial_gap
#print axioms polynomial_defect_negative

end Mazya43PolynomialCertificate
