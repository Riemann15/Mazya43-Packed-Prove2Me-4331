import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Bitwise
import Mathlib.Tactic

/-! Generic balanced-radix extraction, for arbitrary signed integer polynomials.
No numerical certificate assumption occurs in these theorems. -/
namespace Mazya43PackedMath
open scoped BigOperators

def encode (B : ℤ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, a i * B^i

def readDigit (B z : ℤ) (t : ℕ) : ℤ :=
  (((z + B^t/2) / B^t + B/2) % B) - B/2

theorem encode_bound (B : ℤ) (a : ℕ → ℤ) (n : ℕ)
    (hB : 4 ≤ B) (ha : ∀ i < n, 4 * |a i| ≤ B) :
    2 * |encode B a n| < B^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have hn := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    have hc := ha n (Nat.lt_succ_self n)
    have hp : 0 < B^n := pow_pos (by omega) _
    have hB' : (2 : ℤ) + 4*|a n| ≤ 2*B := by omega
    unfold encode at *
    rw [Finset.sum_range_succ]
    have hh := abs_add_le (∑ i ∈ Finset.range n, a i * B^i) (a n * B^n)
    rw [abs_mul, abs_of_pos hp] at hh
    have ht := mul_le_mul_of_nonneg_right hB' (le_of_lt hp)
    rw [pow_succ]
    nlinarith

theorem encode_split (B : ℤ) (a : ℕ → ℤ) (t k : ℕ) :
    encode B a (t+1+k) = encode B a t +
    B^t * (a t + B * encode B (fun i => a (t+1+i)) k) := by
  unfold encode
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have h : (∑ i ∈ Finset.range k, a (t+1+i) * B^(t+1+i)) =
      (B^t*B) * ∑ i ∈ Finset.range k, a (t+1+i) * B^i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_add, pow_one]
    ring
  rw [h]
  ring

theorem read_split (B A low c high : ℤ)
    (hB : 4 ≤ B) (hA : 0 < A)
    (hlow : 2 * |low| < A) (hc : 4 * |c| ≤ B) :
    (((low + A*(c+B*high) + A/2)/A + B/2) % B) - B/2 = c := by
  have hlow' := (le_abs_self low)
  have hlow'' := neg_le_abs low
  have hc' := le_abs_self c
  have hc'' := neg_le_abs c
  have hl : 0 ≤ low + A/2 := by omega
  have hu : low+A/2 < A := by omega
  have hcl : 0 ≤ c+B/2 := by omega
  have hcu : c+B/2 < B := by omega
  have h0 : (low+A/2)/A = 0 := Int.ediv_eq_zero_of_lt hl hu
  have hA0 : A ≠ 0 := ne_of_gt hA
  rw [show low + A*(c+B*high)+A/2 = (low+A/2)+A*(c+B*high) by ring]
  rw [Int.add_mul_ediv_left _ _ hA0,h0,zero_add]
  rw [show c+B*high+B/2 = (c+B/2)+B*high by ring]
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hcl hcu]
  ring

theorem read_encode (B : ℤ) (a : ℕ → ℤ) (n t : ℕ)
    (ht : t < n) (hB : 4 ≤ B) (ha : ∀ i < n, 4 * |a i| ≤ B) :
    readDigit B (encode B a n) t = a t := by
  have he : n = t+1+(n-(t+1)) := by omega
  have hlow := encode_bound B a t hB (fun i hi => ha i (lt_trans hi ht))
  have hp : 0 < B^t := pow_pos (by omega) _
  unfold readDigit
  rw [he, encode_split]
  exact read_split B (B^t) (encode B a t) (a t)
    (encode B (fun i => a (t+1+i)) (n-(t+1))) hB hp hlow (ha t ht)

theorem read_polynomial (B : ℤ) (p : Polynomial ℤ) (t : ℕ)
    (hB : 4 ≤ B) (ha : ∀ i, 4 * |p.coeff i| ≤ B) :
    readDigit B (p.eval B) t = p.coeff t := by
  let n := max p.natDegree t + 1
  have hn : p.natDegree < n := by unfold n; omega
  have ht : t < n := by unfold n; omega
  rw [Polynomial.eval_eq_sum_range' hn]
  exact read_encode B p.coeff n t ht hB (fun i _ => ha i)

/-- Correctness of packed integer multiplication for polynomial convolution,
with the required no-carry bound made explicit. -/
theorem read_product (B : ℤ) (p q : Polynomial ℤ) (t : ℕ)
    (hB : 4 ≤ B) (ha : ∀ i, 4 * |(p*q).coeff i| ≤ B) :
    readDigit B (p.eval B * q.eval B) t = (p*q).coeff t := by
  rw [← Polynomial.eval_mul]
  exact read_polynomial B (p*q) t hB ha

theorem read_weighted_square (B : ℤ) (p q : Polynomial ℤ) (t : ℕ)
    (hB : 4 ≤ B) (ha : ∀ i, 4 * |(p*(q*q)).coeff i| ≤ B) :
    readDigit B (p.eval B * (q.eval B*q.eval B)) t = (p*(q*q)).coeff t := by
  rw [← Polynomial.eval_mul, ← Polynomial.eval_mul]
  exact read_polynomial B (p*(q*q)) t hB ha

/-- The chosen signed-frequency radix cannot produce a spurious zero mode
for coordinate sums in [-48,48]. -/
theorem radix49_zero (x y z : ℤ) (hx : |x| ≤ 48) (hy : |y| ≤ 48) (hz : |z| ≤ 48) :
    x+49*y+49^2*z=0 ↔ x=0 ∧ y=0 ∧ z=0 := by
  constructor
  · intro h
    have hxd : (49:ℤ) ∣ x := ⟨-(y+49*z), by linarith⟩
    have hx' := le_abs_self x
    have hx'' := neg_le_abs x
    obtain ⟨k,hk⟩ := hxd
    have hx0 : x=0 := by omega
    have hy' := le_abs_self y
    have hy'' := neg_le_abs y
    have h1 : y+49*z=0 := by linarith
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

/-- The shift-based implementation agrees exactly with the mathematical
centered digit, including the zero index and negative packed integers. -/
theorem readDigit_shift (bits t : ℕ) (z : ℤ) (hb : 0 < bits) :
    readDigit (2^bits) z t =
      let B : ℤ := (1 : ℤ) <<< bits
      let q := if t = 0 then z else
        (z + ((1 : ℤ) <<< (t*bits-1))) >>> (t*bits)
      (q+B/2)%B-B/2 := by
  simp only [Int.shiftLeft_eq, one_mul]
  unfold readDigit
  by_cases ht : t=0
  · subst t
    simp
  · have htb : 0 < t*bits := Nat.mul_pos (Nat.pos_of_ne_zero ht) hb
    have h1 : t*bits-1+1 = t*bits := by omega
    have h2 : (2:ℤ)^(t*bits)/2 = 2^(t*bits-1) := by
      rw [← h1, pow_succ]
      simp
    simp only [ht, ite_false, Int.shiftRight_eq_div_pow, ← pow_mul, mul_comm bits t]
    rw [h2]
    push_cast
    rfl

#print axioms encode_bound
#print axioms encode_split
#print axioms read_split
#print axioms read_encode
#print axioms read_polynomial
#print axioms read_product
#print axioms read_weighted_square
#print axioms radix49_zero
#print axioms readDigit_shift
end Mazya43PackedMath
