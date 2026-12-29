import TreeMath
import FourierBridge

namespace Mazya43Frequency
open Mazya43Packed Mazya43TreeMath Mazya43PackedMath Mazya43Fourier
open Polynomial MeasureTheory
open scoped BigOperators
noncomputable section

/-- The radix digits lie inside the shifted cube of radius r. -/
def Valid (r i : ℕ) : Prop :=
  i % 49 ≤ 2*r ∧ i/49%49 ≤ 2*r ∧ i/(49*49) ≤ 2*r

theorem block_coeff_zero (bits n data i : ℕ) (hi : n ≤ i) :
    (blockPoly bits n data).coeff i = 0 := by
  induction n generalizing data i with
  | zero => simp [blockPoly]
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [blockPoly, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul]
      simpa using ih (data >>> bits) i (by omega)

theorem valid_block (r s n i : ℕ) (hr : r ≤ 24)
    (hx : s%49+n ≤ 2*r+1) (hy : s/49%49 ≤ 2*r) (hz : s/(49*49) ≤ 2*r)
    (hi : i<n) : Valid r (s+i) := by
  unfold Valid
  omega

theorem tree_shape_semantic (r start : ℕ) (t : Tree) (hr : r ≤ 24)
    (h : treeShape r start t = true) (i : ℕ) (hi : (treePoly t).coeff i ≠ 0) :
    Valid r (start+i) := by
  induction t generalizing start i with
  | zero => simp [treePoly] at hi
  | block n bits data =>
    simp [treeShape] at h
    have hn : i<n := by
      by_contra! hn
      exact hi (block_coeff_zero bits n data i hn)
    exact valid_block r start n i hr h.1.1 h.1.2 h.2 hn
  | join shift lo hi hlo hhi =>
    simp only [treeShape, Bool.and_eq_true] at h
    simp only [treePoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hi
    by_cases hl : (treePoly lo).coeff i = 0
    · simp [hl] at hi
      have hh := hhi (start+shift) h.2 (i-shift) hi.2
      convert hh using 1 <;> omega
    · exact hlo start h.1 i hl

def frequency (r i : ℕ) : Freq :=
  ((i%49 : ℤ) - r, (i/49%49 : ℤ)-r, (i/(49*49) : ℤ)-r)

theorem freq_bounded (r i : ℕ) (h : Valid r i) :
    |(frequency r i).1| ≤ (r:ℤ) ∧
    |(frequency r i).2.1| ≤ (r:ℤ) ∧
    |(frequency r i).2.2| ≤ (r:ℤ) := by
  unfold Valid at h
  unfold frequency
  simp only [abs_le]
  omega

def freqCode (k : Freq) : ℤ := k.1+49*k.2.1+49^2*k.2.2

theorem freqCode_decode (r i : ℕ) :
    freqCode (frequency r i) = (i:ℤ)- (index r : ℤ) := by
  unfold freqCode frequency index
  push_cast
  omega

theorem freqCode_add (k l : Freq) :
    freqCode (k+l) = freqCode k + freqCode l := by
  change (_ : ℤ) = _
  rcases k with ⟨a,b,c⟩
  rcases l with ⟨d,e,f⟩
  unfold freqCode
  change (a+d)+49*(b+e)+49^2*(c+f) = (a+49*b+49^2*c)+(d+49*e+49^2*f)
  ring

theorem zero_iff_index₂ (r s i j : ℕ)
    (hr : Valid r i) (hs : Valid s j) (hrs : r+s ≤ 48) :
    frequency r i + frequency s j = 0 ↔ i+j = index (r+s) := by
  obtain ⟨hx,hy,hz⟩ := freq_bounded r i hr
  obtain ⟨hx',hy',hz'⟩ := freq_bounded s j hs
  let k := frequency r i + frequency s j
  have hc := freqCode_add (frequency r i) (frequency s j)
  rw [freqCode_decode, freqCode_decode] at hc
  have hix : ((index (r+s) : ℕ) : ℤ) = (index r : ℤ)+(index s : ℤ) := by unfold index; push_cast; ring
  have hxk : |k.1| ≤ 48 := by
    change |(frequency r i).1 + (frequency s j).1| ≤ _
    exact (abs_add_le _ _).trans (by omega)
  have hyk : |k.2.1| ≤ 48 := by
    change |(frequency r i).2.1 + (frequency s j).2.1| ≤ _
    exact (abs_add_le _ _).trans (by omega)
  have hzk : |k.2.2| ≤ 48 := by
    change |(frequency r i).2.2 + (frequency s j).2.2| ≤ _
    exact (abs_add_le _ _).trans (by omega)
  have hz0 := radix49_zero k.1 k.2.1 k.2.2 hxk hyk hzk
  constructor
  · intro h
    rw [h] at hc
    norm_num [freqCode] at hc
    omega
  · intro h
    have hcode : freqCode k=0 := by change freqCode (_+_)=0; omega
    exact Prod.ext (hz0.mp hcode).1 (Prod.ext (hz0.mp hcode).2.1 (hz0.mp hcode).2.2)

theorem zero_iff_index₃ (r s i j k : ℕ)
    (hi : Valid r i) (hj : Valid s j) (hk : Valid s k) (hrs : r+s+s ≤ 48) :
    frequency r i + (frequency s j + frequency s k) = 0 ↔ i+j+k = index (r+s+s) := by
  obtain ⟨hx,hy,hz⟩ := freq_bounded r i hi
  obtain ⟨hx',hy',hz'⟩ := freq_bounded s j hj
  obtain ⟨hx'',hy'',hz''⟩ := freq_bounded s k hk
  let l := frequency r i + (frequency s j + frequency s k)
  have hc : freqCode l = (i:ℤ) - index r + ((j:ℤ) - index s + ((k:ℤ)-index s)) := by
    unfold l
    simp only [freqCode_add, freqCode_decode]
  have hix : ((index (r+s+s) : ℕ) : ℤ) = (index r : ℤ)+(index s : ℤ)+(index s : ℤ) := by unfold index; push_cast; ring
  have hxk : |l.1| ≤ 48 := by
    change |(frequency r i).1 + ((frequency s j).1 + (frequency s k).1)| ≤ _
    exact (abs_add_le _ _).trans (by have := abs_add_le (frequency s j).1 (frequency s k).1; omega)
  have hyk : |l.2.1| ≤ 48 := by
    change |(frequency r i).2.1 + ((frequency s j).2.1 + (frequency s k).2.1)| ≤ _
    exact (abs_add_le _ _).trans (by have := abs_add_le (frequency s j).2.1 (frequency s k).2.1; omega)
  have hzk : |l.2.2| ≤ 48 := by
    change |(frequency r i).2.2 + ((frequency s j).2.2 + (frequency s k).2.2)| ≤ _
    exact (abs_add_le _ _).trans (by have := abs_add_le (frequency s j).2.2 (frequency s k).2.2; omega)
  have hz0 := radix49_zero l.1 l.2.1 l.2.2 hxk hyk hzk
  constructor
  · intro h
    change l=0 at h
    rw [h] at hc
    norm_num [freqCode] at hc
    omega
  · intro h
    have hcode : freqCode l=0 := by omega
    exact Prod.ext (hz0.mp hcode).1 (Prod.ext (hz0.mp hcode).2.1 (hz0.mp hcode).2.2)

end
#print axioms tree_shape_semantic
#print axioms freq_bounded
#print axioms freqCode_decode
#print axioms zero_iff_index₂
#print axioms zero_iff_index₃
end Mazya43Frequency
