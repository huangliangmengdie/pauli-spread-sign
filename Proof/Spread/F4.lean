module

public import Spread.Phases

/-! A concrete field with 4 elements, in the polynomial basis modulo
X²+X+1. Bit zero defines the additive character. -/
@[expose] public section
noncomputable section
namespace Spread

inductive F4 where
  | e0 | e1 | e2 | e3
  deriving DecidableEq, Repr

namespace F4
instance : Fintype F4 := ⟨{e0,e1,e2,e3},by intro x; cases x <;> simp⟩
def plus : F4 → F4 → F4
  | e0 => fun x => match x with
    | e0 => e0
    | e1 => e1
    | e2 => e2
    | e3 => e3
  | e1 => fun x => match x with
    | e0 => e1
    | e1 => e0
    | e2 => e3
    | e3 => e2
  | e2 => fun x => match x with
    | e0 => e2
    | e1 => e3
    | e2 => e0
    | e3 => e1
  | e3 => fun x => match x with
    | e0 => e3
    | e1 => e2
    | e2 => e1
    | e3 => e0

def times : F4 → F4 → F4
  | e0 => fun x => match x with
    | e0 => e0
    | e1 => e0
    | e2 => e0
    | e3 => e0
  | e1 => fun x => match x with
    | e0 => e0
    | e1 => e1
    | e2 => e2
    | e3 => e3
  | e2 => fun x => match x with
    | e0 => e0
    | e1 => e2
    | e2 => e3
    | e3 => e1
  | e3 => fun x => match x with
    | e0 => e0
    | e1 => e3
    | e2 => e1
    | e3 => e2

def reciprocal : F4 → F4
  | e0 => e0
  | e1 => e1
  | e2 => e3
  | e3 => e2

def parity : F4 → Bool
  | e0 => false
  | e1 => true
  | e2 => false
  | e3 => true

def exponent : F4 → F4 → Fin 4
  | e0 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 0
    | e3 => 0
  | e1 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 1
    | e3 => 2
  | e2 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 1
    | e3 => 3
  | e3 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 0
    | e3 => 3

instance : Zero F4 := ⟨e0⟩
instance : One F4 := ⟨e1⟩
instance : Neg F4 := ⟨id⟩
instance : Add F4 := ⟨plus⟩
instance : Mul F4 := ⟨times⟩
instance : Inv F4 := ⟨reciprocal⟩

set_option maxHeartbeats 1200000 in
instance : Field F4 where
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
lemma phase_table : ∀ t x y : F4, exponent t (x+y) =
    exponent t x + exponent t y + if parity (t*x*y) then 2 else 0 := by
  decide +kernel

instance : System F4 where
  twice := by decide +kernel
  c x := paritySign (parity x)
  zero_c := by rfl
  add_c x y := by
    have h : ∀ x y : F4, parity (x+y) = (parity x ^^ parity y) := by decide +kernel
    rw [h,parity_add]
  nontrivial := ⟨e1,by rfl⟩
  q t x := root4 (exponent t x)
  zero_q t := by cases t <;> rfl
  add_q t x y := by rw [phase_table,root_add]

@[simp] lemma dimension : dim F4 = 4 := by
  rw [dim,show Fintype.card F4 = 4 by decide +kernel]
  norm_num

theorem sum_all {M : Type} [AddCommMonoid M] (f : F4 → M) :
    ∑ x, f x = f e0 + f e1 + f e2 + f e3 := by
  have h : (Finset.univ : Finset F4) = {e0,e1,e2,e3} := by decide +kernel
  rw [h]
  simp [add_comm,add_left_comm]

end F4
end Spread
