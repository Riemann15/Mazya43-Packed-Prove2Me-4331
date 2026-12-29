import PackedG1
import PackedG2
import PackedG3
import PackedH

namespace Mazya43Packed
def q : Int := 30000
def Q : Int := 65536
def asRat (n d : Int) : Rat := (n : Rat) / (d : Rat)
def contribution (linear square : GI) (r s : Nat) : Rat :=
  2 * asRat linear.re (q^r*Q) - asRat square.re (q^s*Q^2)

def packedLower : Rat :=
  contribution (constantCoeff 80 24 (G1.linearWeight.mul G1.certificate))
    (constantCoeff 80 46 (G1.squareWeight.mul (G1.certificate.mul G1.certificate))) 2 2 +
  contribution (constantCoeff 80 24 (G2.linearWeight.mul G2.certificate))
    (constantCoeff 80 46 (G2.squareWeight.mul (G2.certificate.mul G2.certificate))) 2 2 +
  contribution (constantCoeff 80 24 (G3.linearWeight.mul G3.certificate))
    (constantCoeff 80 46 (G3.squareWeight.mul (G3.certificate.mul G3.certificate))) 2 2 +
  contribution (constantCoeff 136 25 (H.linearWeight.mul H.certificate))
    (constantCoeff 136 48 (H.squareWeight.mul (H.certificate.mul H.certificate))) 3 4

theorem packed_exact :
    packedLower = 364124663688583479446684197 / 48318382080000000000000000 := by
  unfold packedLower
  rw [G1.linear_value, G1.square_value, G2.linear_value, G2.square_value,
    G3.linear_value, G3.square_value, H.linear_value, H.square_value]
  decide +kernel

theorem packed_gap :
    packedLower - (9/8 : Rat) * (83564077/12500000) =
      733373630214865046684197 / 48318382080000000000000000 := by
  rw [packed_exact]
  decide +kernel

theorem packed_negative :
    (83564077/12500000 : Rat) - (8/9)*packedLower < 0 := by
  rw [packed_exact]
  decide +kernel

#print axioms packed_exact
#print axioms packed_gap
#print axioms packed_negative
end Mazya43Packed
