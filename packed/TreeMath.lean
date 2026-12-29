import PackedMath
import PackedBasic

namespace Mazya43TreeMath
open Mazya43Packed Mazya43PackedMath Polynomial
open scoped BigOperators

noncomputable section
abbrev P := Polynomial ℤ

def blockPoly (bits : ℕ) : ℕ → ℕ → P
  | 0, _ => 0
  | n+1, data => C (signedDigit bits data) + X * blockPoly bits n (data >>> bits)

def blockMajor (bits : ℕ) : ℕ → ℕ → P
  | 0, _ => 0
  | n+1, data => C |signedDigit bits data| + X * blockMajor bits n (data >>> bits)

def treePoly : Tree → P
  | .zero => 0
  | .block n bits data => blockPoly bits n data
  | .join shift lo hi => treePoly lo + X^shift * treePoly hi

def treeMajor : Tree → P
  | .zero => 0
  | .block n bits data => blockMajor bits n data
  | .join shift lo hi => treeMajor lo + X^shift * treeMajor hi

theorem block_eval (radix bits n data : ℕ) :
    (blockPoly bits n data).eval (2^radix) = blockPack radix bits n data := by
  induction n generalizing data with
  | zero => simp [blockPoly, blockPack]
  | succ n ih =>
    simp only [blockPoly, blockPack, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, ih, Int.shiftLeft_eq]
    ring

theorem tree_eval (radix : ℕ) (t : Tree) :
    (treePoly t).eval (2^radix) = treePack radix t := by
  induction t with
  | zero => simp [treePoly, treePack]
  | block n bits data => exact block_eval _ _ _ _
  | join shift lo hi il ih =>
    simp only [treePoly, treePack, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, il, ih, Int.shiftLeft_eq, ← pow_mul]
    ring

theorem block_major_eval (bits n data : ℕ) :
    (blockMajor bits n data).eval 1 = (blockBound bits n data : ℤ) := by
  induction n generalizing data with
  | zero => simp [blockMajor, blockBound]
  | succ n ih =>
    simp [blockMajor, blockBound, ih, Int.natCast_natAbs]

theorem tree_major_eval (t : Tree) :
    (treeMajor t).eval 1 = (treeBound t : ℤ) := by
  induction t with
  | zero => simp [treeMajor, treeBound]
  | block n bits data => exact block_major_eval _ _ _
  | join shift lo hi il ih => simp [treeMajor, treeBound, il, ih]

def Dom (p q : P) : Prop := ∀ i, |p.coeff i| ≤ q.coeff i

theorem dom_zero : Dom 0 0 := by intro i; simp
theorem dom_C (c : ℤ) : Dom (C c) (C |c|) := by
  intro i
  rw [Polynomial.coeff_C, Polynomial.coeff_C]
  split <;> simp
theorem dom_Xpow (n : ℕ) : Dom (X^n) (X^n) := by
  intro i
  rw [coeff_X_pow]
  split <;> norm_num

theorem dom_add {p q a b : P} (h : Dom p a) (k : Dom q b) : Dom (p+q) (a+b) := by
  intro i
  simp only [Polynomial.coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (h i) (k i))

theorem dom_sub {p q a b : P} (h : Dom p a) (k : Dom q b) : Dom (p-q) (a+b) := by
  intro i
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add]
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (h i) (k i))

theorem dom_mul {p q a b : P} (h : Dom p a) (k : Dom q b) : Dom (p*q) (a*b) := by
  intro i
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul (h j.1) (k j.2) (abs_nonneg _) (le_trans (abs_nonneg _) (h j.1))

theorem dom_block (bits n data : ℕ) : Dom (blockPoly bits n data) (blockMajor bits n data) := by
  induction n generalizing data with
  | zero => exact dom_zero
  | succ n ih =>
    simp only [blockPoly, blockMajor]
    apply dom_add (dom_C _)
    exact dom_mul (by simpa using dom_Xpow 1) (ih _)

theorem dom_tree (t : Tree) : Dom (treePoly t) (treeMajor t) := by
  induction t with
  | zero => exact dom_zero
  | block n bits data => exact dom_block _ _ _
  | join shift lo hi h k =>
    exact dom_add h (dom_mul (dom_Xpow _) k)

theorem dom_coeff {p q : P} (h : Dom p q) (i : ℕ) :
    |p.coeff i| ≤ q.eval 1 := by
  have hn : ∀ j, 0 ≤ q.coeff j := fun j => (abs_nonneg _).trans (h j)
  let n := max q.natDegree i + 1
  have hd : q.natDegree < n := by unfold n; omega
  have hi : i < n := by unfold n; omega
  rw [Polynomial.eval_eq_sum_range' hd]
  simp only [one_pow, mul_one]
  exact (h i).trans (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_range.mpr hi))

abbrev GP := P × P

def gmul (p q : GP) : GP :=
  (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1)

def mmul (p q : GP) : GP :=
  (p.1*q.1+p.2*q.2,p.1*q.2+p.2*q.1)

def mass (q : GP) : ℤ := q.1.eval 1 + q.2.eval 1

def gdom (p q : GP) : Prop := Dom p.1 q.1 ∧ Dom p.2 q.2

def pairPoly (a b : Tree) : GP := (treePoly a, treePoly b)
def pairMajor (a b : Tree) : GP := (treeMajor a, treeMajor b)
def peval (p : GP) (B : ℤ) : GI := ⟨p.1.eval B,p.2.eval B⟩
def pcoeff (p : GP) (t : ℕ) : GI := ⟨p.1.coeff t,p.2.coeff t⟩

theorem gdom_pair (a b : Tree) : gdom (pairPoly a b) (pairMajor a b) :=
  ⟨dom_tree a,dom_tree b⟩

theorem gdom_mul {p q a b : GP} (h : gdom p a) (k : gdom q b) :
    gdom (gmul p q) (mmul a b) :=
  ⟨dom_sub (dom_mul h.1 k.1) (dom_mul h.2 k.2),
    dom_add (dom_mul h.1 k.2) (dom_mul h.2 k.1)⟩

theorem mass_pair (a b : Tree) :
    mass (pairMajor a b) = (treeBound a + treeBound b : ℕ) := by
  simp [mass, pairMajor, tree_major_eval]

theorem mass_mul (p q : GP) : mass (mmul p q) = mass p * mass q := by
  simp [mass, mmul]
  ring

theorem gdom_bound {p q : GP} (h : gdom p q) (j : ℕ) :
    |p.1.coeff j| ≤ mass q ∧ |p.2.coeff j| ≤ mass q := by
  have h1 := dom_coeff h.1 j
  have h2 := dom_coeff h.2 j
  unfold mass
  constructor <;> linarith [abs_nonneg (p.1.coeff j), abs_nonneg (p.2.coeff j)]

theorem peval_pair (bits : ℕ) (a b : Tree) :
    peval (pairPoly a b) (2^bits) = ⟨treePack bits a, treePack bits b⟩ := by
  simp [peval, pairPoly, tree_eval]

theorem peval_mul (B : ℤ) (p q : GP) :
    peval (gmul p q) B = (peval p B).mul (peval q B) := by
  simp [peval, gmul, GI.mul]

theorem pcoeff_of_eval (bits r : ℕ) (p q : GP) (h : gdom p q)
    (hb : 2 ≤ bits) (hbound : 4*mass q ≤ 2^bits) :
    Mazya43Packed.constantCoeff bits r (peval p (2^bits)) = pcoeff p (index r) := by
  have hb' : (4:ℤ) ≤ 2^bits := by
    calc 4 = (2:ℤ)^2 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hb
  have hr' (i : ℕ) : 4 * |p.1.coeff i| ≤ (2:ℤ)^bits := by
    have := (gdom_bound h i).1
    linarith
  have hi' (i : ℕ) : 4 * |p.2.coeff i| ≤ (2:ℤ)^bits := by
    have := (gdom_bound h i).2
    linarith
  have hr := read_polynomial (2^bits) p.1 (index r) hb' hr'
  have hi := read_polynomial (2^bits) p.2 (index r) hb' hi'
  rw [readDigit_shift bits _ _ (by omega)] at hr hi
  unfold Mazya43Packed.constantCoeff peval pcoeff digit centered base
  simp only
  rw [hr,hi]

/-- Exact polynomial coefficients from compact tree inputs, with an explicit
majorant bound (verified on the deposited data in the witness modules). -/
theorem product_tree_exact (bits r : ℕ) (a b c d : Tree)
    (hb : 2 ≤ bits)
    (hbound : 4*(treeBound a+treeBound b)*(treeBound c+treeBound d) ≤ 2^bits) :
    pcoeff (gmul (pairPoly a b) (pairPoly c d)) (index r) =
      Mazya43Packed.constantCoeff bits r
        ((GI.mk (treePack bits a) (treePack bits b)).mul
          (GI.mk (treePack bits c) (treePack bits d))) := by
  have h := pcoeff_of_eval bits r _ _ (gdom_mul (gdom_pair a b) (gdom_pair c d)) hb (by
    rw [mass_mul, mass_pair, mass_pair]
    exact_mod_cast (show 4*((treeBound a+treeBound b)*(treeBound c+treeBound d)) ≤ 2^bits by
      simpa [Nat.mul_assoc] using hbound))
  rw [peval_mul, peval_pair, peval_pair] at h
  exact h.symm

theorem square_tree_exact (bits r : ℕ) (a b c d : Tree)
    (hb : 2 ≤ bits)
    (hbound : 4*(treeBound a+treeBound b)*((treeBound c+treeBound d)^2) ≤ 2^bits) :
    pcoeff (gmul (pairPoly a b) (gmul (pairPoly c d) (pairPoly c d))) (index r) =
      Mazya43Packed.constantCoeff bits r
        ((GI.mk (treePack bits a) (treePack bits b)).mul
          ((GI.mk (treePack bits c) (treePack bits d)).mul
            (GI.mk (treePack bits c) (treePack bits d)))) := by
  have h := pcoeff_of_eval bits r _ _ (gdom_mul (gdom_pair a b)
      (gdom_mul (gdom_pair c d) (gdom_pair c d))) hb (by
    rw [mass_mul, mass_mul, mass_pair, mass_pair]
    exact_mod_cast (show 4*((treeBound a+treeBound b)*((treeBound c+treeBound d)*(treeBound c+treeBound d))) ≤ 2^bits by
      simpa [pow_two, Nat.mul_assoc] using hbound))
  rw [peval_mul, peval_mul, peval_pair, peval_pair] at h
  exact h.symm


end
#print axioms tree_eval
#print axioms tree_major_eval
#print axioms dom_tree
#print axioms gdom_mul
#print axioms gdom_bound
#print axioms pcoeff_of_eval
#print axioms product_tree_exact
#print axioms square_tree_exact
end Mazya43TreeMath
