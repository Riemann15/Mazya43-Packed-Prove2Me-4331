import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open MeasureTheory
open scoped BigOperators
namespace Mazya43Fourier
noncomputable section

def mode (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))

def period : ℝ := 2 * Real.pi

theorem mode_interval (k : ℤ) :
    (∫ x in (0 : ℝ)..period, mode k x) =
      if k = 0 then (period : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [mode, intervalIntegral.integral_const, Algebra.smul_def]
  · rw [if_neg hk]
    unfold mode
    have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have he : Complex.exp ((k : ℂ) * Complex.I * (period : ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I k using 1
      unfold period
      push_cast
      ring
    rw [he]
    simp

def boxμ : Measure ℝ := volume.restrict (Set.Ioc 0 period)
instance : IsFiniteMeasure boxμ := by
  unfold boxμ
  infer_instance

theorem mode_box (k : ℤ) :
    (∫ x, mode k x ∂boxμ) = if k = 0 then (period : ℂ) else 0 := by
  rw [← mode_interval]
  exact (intervalIntegral.integral_of_le (by unfold period; positivity)).symm

abbrev Freq := ℤ × ℤ × ℤ
abbrev Point := ℝ × ℝ × ℝ

def mode3 (k : Freq) (x : Point) : ℂ :=
  mode k.1 x.1 * (mode k.2.1 x.2.1 * mode k.2.2 x.2.2)

def boxμ3 : Measure Point := boxμ.prod (boxμ.prod boxμ)
instance : IsFiniteMeasure boxμ3 := by
  unfold boxμ3
  infer_instance

theorem mode3_box (k : Freq) :
    (∫ x, mode3 k x ∂boxμ3) =
      if k = 0 then (period : ℂ)^3 else 0 := by
  rcases k with ⟨a,b,c⟩
  unfold boxμ3 mode3
  change (∫ x, mode a x.1 * (mode b x.2.1 * mode c x.2.2) ∂boxμ.prod (boxμ.prod boxμ)) = _
  rw [integral_prod_mul (mode a) (fun y : ℝ × ℝ => mode b y.1 * mode c y.2)]
  rw [integral_prod_mul (mode b) (mode c), mode_box, mode_box, mode_box]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    simp [ha,hb,hc] <;> ring

theorem mode_norm (k : ℤ) (x : ℝ) : ‖mode k x‖ = 1 := by
  simp [mode, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem mode3_norm (k : Freq) (x : Point) : ‖mode3 k x‖ = 1 := by
  simp [mode3, mode_norm]

theorem mode3_integrable (k : Freq) : Integrable (mode3 k) boxμ3 := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
  · unfold mode3 mode
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => le_of_eq (mode3_norm k x)

theorem finite_sum_integral {ι : Type*} (s : Finset ι)
    (k : ι → Freq) (a : ι → ℂ) :
    (∫ x, ∑ i ∈ s, a i * mode3 (k i) x ∂boxμ3) =
    ∑ i ∈ s, a i * (if k i = 0 then (period : ℂ)^3 else 0) := by
  rw [integral_finsetSum s (fun i _ => (mode3_integrable (k i)).const_mul (a i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, mode3_box]

theorem mode_mul (k l : ℤ) (x : ℝ) :
    mode k x * mode l x = mode (k+l) x := by
  unfold mode
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem mode3_mul (k l : Freq) (x : Point) :
    mode3 k x * mode3 l x = mode3 (k+l) x := by
  unfold mode3
  change _ = mode (k.1+l.1) x.1 * (mode (k.2.1+l.2.1) x.2.1 * mode (k.2.2+l.2.2) x.2.2)
  rw [← mode_mul, ← mode_mul, ← mode_mul]
  ring

/-- Multiply two finite Fourier polynomials and integrate by the constant mode.
The finite indexing sets may contain repeated frequencies. -/
theorem product_integral {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (k : ι → Freq) (l : κ → Freq) (a : ι → ℂ) (b : κ → ℂ) :
    (∫ x, (∑ i ∈ s, a i * mode3 (k i) x) *
          (∑ j ∈ t, b j * mode3 (l j) x) ∂boxμ3) =
      ∑ ij ∈ s ×ˢ t, (a ij.1 * b ij.2) *
        (if k ij.1 + l ij.2 = 0 then (period : ℂ)^3 else 0) := by
  have h (x : Point) :
      (∑ i ∈ s, a i * mode3 (k i) x) *
          (∑ j ∈ t, b j * mode3 (l j) x) =
      ∑ ij ∈ s ×ˢ t, (a ij.1 * b ij.2) * mode3 (k ij.1 + l ij.2) x := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← mode3_mul]
    ring
  simp_rw [h]
  exact finite_sum_integral (s ×ˢ t) (fun ij => k ij.1 + l ij.2) (fun ij => a ij.1 * b ij.2)

/-- Weighted-square convolution, written with three independent index sets. -/
theorem weighted_square_integral {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (k : ι → Freq) (l : κ → Freq) (a : ι → ℂ) (b : κ → ℂ) :
    (∫ x, (∑ i ∈ s, a i * mode3 (k i) x) *
          (∑ j ∈ t, b j * mode3 (l j) x)^2 ∂boxμ3) =
      ∑ ij ∈ s ×ˢ (t ×ˢ t), (a ij.1 * (b ij.2.1 * b ij.2.2)) *
        (if k ij.1 + (l ij.2.1 + l ij.2.2) = 0 then (period : ℂ)^3 else 0) := by
  have h (x : Point) :
      (∑ j ∈ t, b j * mode3 (l j) x)^2 =
      ∑ jj ∈ t ×ˢ t, (b jj.1 * b jj.2) * mode3 (l jj.1 + l jj.2) x := by
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← mode3_mul]
    ring
  simp_rw [h]
  exact product_integral s (t ×ˢ t) k (fun jj => l jj.1 + l jj.2) a
    (fun jj => b jj.1 * b jj.2)

end
#print axioms mode_interval
#print axioms mode_box
#print axioms mode3_box
#print axioms mode3_integrable
#print axioms finite_sum_integral
#print axioms mode3_mul
#print axioms product_integral
#print axioms weighted_square_integral
end Mazya43Fourier
