module

public import Spread.Phases

/-! A concrete field with 8 elements, in the polynomial basis modulo
X³+X+1. Bit zero defines the additive character. -/
@[expose] public section
noncomputable section
namespace Spread

inductive F8 where
  | e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7
  deriving DecidableEq, Repr

namespace F8
instance : Fintype F8 := ⟨{e0,e1,e2,e3,e4,e5,e6,e7},by intro x; cases x <;> simp⟩
def plus : F8 → F8 → F8
  | e0 => fun x => match x with
    | e0 => e0
    | e1 => e1
    | e2 => e2
    | e3 => e3
    | e4 => e4
    | e5 => e5
    | e6 => e6
    | e7 => e7
  | e1 => fun x => match x with
    | e0 => e1
    | e1 => e0
    | e2 => e3
    | e3 => e2
    | e4 => e5
    | e5 => e4
    | e6 => e7
    | e7 => e6
  | e2 => fun x => match x with
    | e0 => e2
    | e1 => e3
    | e2 => e0
    | e3 => e1
    | e4 => e6
    | e5 => e7
    | e6 => e4
    | e7 => e5
  | e3 => fun x => match x with
    | e0 => e3
    | e1 => e2
    | e2 => e1
    | e3 => e0
    | e4 => e7
    | e5 => e6
    | e6 => e5
    | e7 => e4
  | e4 => fun x => match x with
    | e0 => e4
    | e1 => e5
    | e2 => e6
    | e3 => e7
    | e4 => e0
    | e5 => e1
    | e6 => e2
    | e7 => e3
  | e5 => fun x => match x with
    | e0 => e5
    | e1 => e4
    | e2 => e7
    | e3 => e6
    | e4 => e1
    | e5 => e0
    | e6 => e3
    | e7 => e2
  | e6 => fun x => match x with
    | e0 => e6
    | e1 => e7
    | e2 => e4
    | e3 => e5
    | e4 => e2
    | e5 => e3
    | e6 => e0
    | e7 => e1
  | e7 => fun x => match x with
    | e0 => e7
    | e1 => e6
    | e2 => e5
    | e3 => e4
    | e4 => e3
    | e5 => e2
    | e6 => e1
    | e7 => e0

def times : F8 → F8 → F8
  | e0 => fun x => match x with
    | e0 => e0
    | e1 => e0
    | e2 => e0
    | e3 => e0
    | e4 => e0
    | e5 => e0
    | e6 => e0
    | e7 => e0
  | e1 => fun x => match x with
    | e0 => e0
    | e1 => e1
    | e2 => e2
    | e3 => e3
    | e4 => e4
    | e5 => e5
    | e6 => e6
    | e7 => e7
  | e2 => fun x => match x with
    | e0 => e0
    | e1 => e2
    | e2 => e4
    | e3 => e6
    | e4 => e3
    | e5 => e1
    | e6 => e7
    | e7 => e5
  | e3 => fun x => match x with
    | e0 => e0
    | e1 => e3
    | e2 => e6
    | e3 => e5
    | e4 => e7
    | e5 => e4
    | e6 => e1
    | e7 => e2
  | e4 => fun x => match x with
    | e0 => e0
    | e1 => e4
    | e2 => e3
    | e3 => e7
    | e4 => e6
    | e5 => e2
    | e6 => e5
    | e7 => e1
  | e5 => fun x => match x with
    | e0 => e0
    | e1 => e5
    | e2 => e1
    | e3 => e4
    | e4 => e2
    | e5 => e7
    | e6 => e3
    | e7 => e6
  | e6 => fun x => match x with
    | e0 => e0
    | e1 => e6
    | e2 => e7
    | e3 => e1
    | e4 => e5
    | e5 => e3
    | e6 => e2
    | e7 => e4
  | e7 => fun x => match x with
    | e0 => e0
    | e1 => e7
    | e2 => e5
    | e3 => e2
    | e4 => e1
    | e5 => e6
    | e6 => e4
    | e7 => e3

def reciprocal : F8 → F8
  | e0 => e0
  | e1 => e1
  | e2 => e5
  | e3 => e6
  | e4 => e7
  | e5 => e2
  | e6 => e3
  | e7 => e4

def parity : F8 → Bool
  | e0 => false
  | e1 => true
  | e2 => false
  | e3 => true
  | e4 => false
  | e5 => true
  | e6 => false
  | e7 => true

def exponent : F8 → F8 → Fin 4
  | e0 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 0
    | e3 => 0
    | e4 => 0
    | e5 => 0
    | e6 => 0
    | e7 => 0
  | e1 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 0
    | e3 => 1
    | e4 => 0
    | e5 => 1
    | e6 => 2
    | e7 => 3
  | e2 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 1
    | e3 => 1
    | e4 => 1
    | e5 => 3
    | e6 => 2
    | e7 => 0
  | e3 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 1
    | e3 => 2
    | e4 => 1
    | e5 => 0
    | e6 => 0
    | e7 => 3
  | e4 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 0
    | e3 => 2
    | e4 => 1
    | e5 => 1
    | e6 => 3
    | e7 => 1
  | e5 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 0
    | e3 => 3
    | e4 => 1
    | e5 => 2
    | e6 => 1
    | e7 => 0
  | e6 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 1
    | e3 => 3
    | e4 => 0
    | e5 => 2
    | e6 => 3
    | e7 => 3
  | e7 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 1
    | e3 => 0
    | e4 => 0
    | e5 => 3
    | e6 => 1
    | e7 => 2

instance : Zero F8 := ⟨e0⟩
instance : One F8 := ⟨e1⟩
instance : Neg F8 := ⟨id⟩
instance : Add F8 := ⟨plus⟩
instance : Mul F8 := ⟨times⟩
instance : Inv F8 := ⟨reciprocal⟩

set_option maxHeartbeats 1200000 in
instance : Field F8 where
  add_assoc := by decide +kernel
  zero_add := by decide +kernel
  add_zero := by decide +kernel
  add_comm := by decide +kernel
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  zero_mul := by decide +kernel
  mul_zero := by decide +kernel
  left_distrib := by decide +kernel
  right_distrib := by decide +kernel
  neg_add_cancel := by decide +kernel
  mul_comm := by decide +kernel
  exists_pair_ne := ⟨e0,e1,by decide⟩
  mul_inv_cancel := by decide +kernel
  inv_zero := by decide +kernel
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _

set_option maxHeartbeats 2400000 in
lemma phase_table : ∀ t x y : F8, exponent t (x+y) =
    exponent t x + exponent t y + if parity (t*x*y) then 2 else 0 := by
  decide +kernel

instance : System F8 where
  twice := by decide +kernel
  c x := paritySign (parity x)
  zero_c := by rfl
  add_c x y := by
    have h : ∀ x y : F8, parity (x+y) = (parity x ^^ parity y) := by decide +kernel
    rw [h,parity_add]
  nontrivial := ⟨e1,by rfl⟩
  q t x := root4 (exponent t x)
  zero_q t := by cases t <;> rfl
  add_q t x y := by rw [phase_table,root_add]

@[simp] lemma dimension : dim F8 = 8 := by
  rw [dim,show Fintype.card F8 = 8 by decide +kernel]
  norm_num

theorem sum_all {M : Type} [AddCommMonoid M] (f : F8 → M) :
    ∑ x, f x = f e0 + f e1 + f e2 + f e3 + f e4 + f e5 + f e6 + f e7 := by
  have h : (Finset.univ : Finset F8) = {e0,e1,e2,e3,e4,e5,e6,e7} := by decide +kernel
  rw [h]
  simp [add_comm,add_left_comm]

end F8
end Spread
