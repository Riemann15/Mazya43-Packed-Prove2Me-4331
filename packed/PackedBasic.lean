import Std

/-! Exact integer operations for balanced radix packing.
The separate analytic bridge justifies the digit extraction on bounded
polynomial coefficients. This file is purely executable arithmetic. -/
namespace Mazya43Packed
def join (n l r : Nat) : Nat := (l <<< n) + r

def base (bits : Nat) : Int := (1 : Int) <<< bits
def centered (bits : Nat) (z : Int) : Int :=
  (z + base bits / 2) % base bits - base bits / 2

def digit (bits : Nat) (z : Int) (t : Nat) : Int :=
  centered bits (if t = 0 then z else
    (z + ((1 : Int) <<< (t*bits - 1))) >>> (t*bits))

structure GI where
  re : Int
  im : Int
  deriving Repr, DecidableEq

def GI.mul (a b : GI) : GI :=
  ⟨a.re*b.re-a.im*b.im, a.re*b.im+a.im*b.re⟩

def index (r : Nat) : Nat := r * (1+49+49*49)

def constantCoeff (bits radius : Nat) (p : GI) : GI :=
  ⟨digit bits p.re (index radius), digit bits p.im (index radius)⟩

/-- Compact, signed coefficient data, using two's-complement digits in
small blocks and sparse joins to avoid enormous recursions. -/
inductive Tree where
  | zero
  | block (n bits data : Nat)
  | join (shift : Nat) (lo hi : Tree)
  deriving Repr

def signedDigit (bits data : Nat) : Int :=
  let d := data % (1 <<< bits)
  if d < (1 <<< (bits-1)) then Int.ofNat d else Int.ofNat d - Int.ofNat (1 <<< bits)

def blockPack (radix bits : Nat) : Nat → Nat → Int
  | 0, _ => 0
  | n+1, data => signedDigit bits data +
      (blockPack radix bits n (data >>> bits) <<< radix)

def blockBound (bits : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, data => (signedDigit bits data).natAbs + blockBound bits n (data >>> bits)

def treePack (radix : Nat) : Tree → Int
  | .zero => 0
  | .block n bits data => blockPack radix bits n data
  | .join shift lo hi => treePack radix lo + (treePack radix hi <<< (radix*shift))

def treeBound : Tree → Nat
  | .zero => 0
  | .block n bits data => blockBound bits n data
  | .join _ lo hi => treeBound lo + treeBound hi

/-- Check that every leaf occupies valid indices of the shifted frequency cube.
Radix 49 leaves unused digits for the coordinate padding. -/
def treeShape (r start : Nat) : Tree → Bool
  | .zero => true
  | .block n _ _ => (start % 49 + n ≤ 2*r+1) &&
      ((start / 49) % 49 ≤ 2*r) && (start / (49*49) ≤ 2*r)
  | .join shift lo hi => treeShape r start lo && treeShape r (start+shift) hi
end Mazya43Packed
