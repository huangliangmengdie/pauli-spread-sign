module

public import Spread.Phases

/-! A concrete field with 16 elements, in the polynomial basis modulo
X⁴+X+1. Bit zero defines the additive character. -/
@[expose] public section
noncomputable section
namespace Spread

inductive F16 where
  | e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9 | e10 | e11 | e12 | e13 | e14 | e15
  deriving DecidableEq, Repr

namespace F16
instance : Fintype F16 := ⟨{e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15},by intro x; cases x <;> simp⟩
def plus : F16 → F16 → F16
  | e0 => fun x => match x with
    | e0 => e0
    | e1 => e1
    | e2 => e2
    | e3 => e3
    | e4 => e4
    | e5 => e5
    | e6 => e6
    | e7 => e7
    | e8 => e8
    | e9 => e9
    | e10 => e10
    | e11 => e11
    | e12 => e12
    | e13 => e13
    | e14 => e14
    | e15 => e15
  | e1 => fun x => match x with
    | e0 => e1
    | e1 => e0
    | e2 => e3
    | e3 => e2
    | e4 => e5
    | e5 => e4
    | e6 => e7
    | e7 => e6
    | e8 => e9
    | e9 => e8
    | e10 => e11
    | e11 => e10
    | e12 => e13
    | e13 => e12
    | e14 => e15
    | e15 => e14
  | e2 => fun x => match x with
    | e0 => e2
    | e1 => e3
    | e2 => e0
    | e3 => e1
    | e4 => e6
    | e5 => e7
    | e6 => e4
    | e7 => e5
    | e8 => e10
    | e9 => e11
    | e10 => e8
    | e11 => e9
    | e12 => e14
    | e13 => e15
    | e14 => e12
    | e15 => e13
  | e3 => fun x => match x with
    | e0 => e3
    | e1 => e2
    | e2 => e1
    | e3 => e0
    | e4 => e7
    | e5 => e6
    | e6 => e5
    | e7 => e4
    | e8 => e11
    | e9 => e10
    | e10 => e9
    | e11 => e8
    | e12 => e15
    | e13 => e14
    | e14 => e13
    | e15 => e12
  | e4 => fun x => match x with
    | e0 => e4
    | e1 => e5
    | e2 => e6
    | e3 => e7
    | e4 => e0
    | e5 => e1
    | e6 => e2
    | e7 => e3
    | e8 => e12
    | e9 => e13
    | e10 => e14
    | e11 => e15
    | e12 => e8
    | e13 => e9
    | e14 => e10
    | e15 => e11
  | e5 => fun x => match x with
    | e0 => e5
    | e1 => e4
    | e2 => e7
    | e3 => e6
    | e4 => e1
    | e5 => e0
    | e6 => e3
    | e7 => e2
    | e8 => e13
    | e9 => e12
    | e10 => e15
    | e11 => e14
    | e12 => e9
    | e13 => e8
    | e14 => e11
    | e15 => e10
  | e6 => fun x => match x with
    | e0 => e6
    | e1 => e7
    | e2 => e4
    | e3 => e5
    | e4 => e2
    | e5 => e3
    | e6 => e0
    | e7 => e1
    | e8 => e14
    | e9 => e15
    | e10 => e12
    | e11 => e13
    | e12 => e10
    | e13 => e11
    | e14 => e8
    | e15 => e9
  | e7 => fun x => match x with
    | e0 => e7
    | e1 => e6
    | e2 => e5
    | e3 => e4
    | e4 => e3
    | e5 => e2
    | e6 => e1
    | e7 => e0
    | e8 => e15
    | e9 => e14
    | e10 => e13
    | e11 => e12
    | e12 => e11
    | e13 => e10
    | e14 => e9
    | e15 => e8
  | e8 => fun x => match x with
    | e0 => e8
    | e1 => e9
    | e2 => e10
    | e3 => e11
    | e4 => e12
    | e5 => e13
    | e6 => e14
    | e7 => e15
    | e8 => e0
    | e9 => e1
    | e10 => e2
    | e11 => e3
    | e12 => e4
    | e13 => e5
    | e14 => e6
    | e15 => e7
  | e9 => fun x => match x with
    | e0 => e9
    | e1 => e8
    | e2 => e11
    | e3 => e10
    | e4 => e13
    | e5 => e12
    | e6 => e15
    | e7 => e14
    | e8 => e1
    | e9 => e0
    | e10 => e3
    | e11 => e2
    | e12 => e5
    | e13 => e4
    | e14 => e7
    | e15 => e6
  | e10 => fun x => match x with
    | e0 => e10
    | e1 => e11
    | e2 => e8
    | e3 => e9
    | e4 => e14
    | e5 => e15
    | e6 => e12
    | e7 => e13
    | e8 => e2
    | e9 => e3
    | e10 => e0
    | e11 => e1
    | e12 => e6
    | e13 => e7
    | e14 => e4
    | e15 => e5
  | e11 => fun x => match x with
    | e0 => e11
    | e1 => e10
    | e2 => e9
    | e3 => e8
    | e4 => e15
    | e5 => e14
    | e6 => e13
    | e7 => e12
    | e8 => e3
    | e9 => e2
    | e10 => e1
    | e11 => e0
    | e12 => e7
    | e13 => e6
    | e14 => e5
    | e15 => e4
  | e12 => fun x => match x with
    | e0 => e12
    | e1 => e13
    | e2 => e14
    | e3 => e15
    | e4 => e8
    | e5 => e9
    | e6 => e10
    | e7 => e11
    | e8 => e4
    | e9 => e5
    | e10 => e6
    | e11 => e7
    | e12 => e0
    | e13 => e1
    | e14 => e2
    | e15 => e3
  | e13 => fun x => match x with
    | e0 => e13
    | e1 => e12
    | e2 => e15
    | e3 => e14
    | e4 => e9
    | e5 => e8
    | e6 => e11
    | e7 => e10
    | e8 => e5
    | e9 => e4
    | e10 => e7
    | e11 => e6
    | e12 => e1
    | e13 => e0
    | e14 => e3
    | e15 => e2
  | e14 => fun x => match x with
    | e0 => e14
    | e1 => e15
    | e2 => e12
    | e3 => e13
    | e4 => e10
    | e5 => e11
    | e6 => e8
    | e7 => e9
    | e8 => e6
    | e9 => e7
    | e10 => e4
    | e11 => e5
    | e12 => e2
    | e13 => e3
    | e14 => e0
    | e15 => e1
  | e15 => fun x => match x with
    | e0 => e15
    | e1 => e14
    | e2 => e13
    | e3 => e12
    | e4 => e11
    | e5 => e10
    | e6 => e9
    | e7 => e8
    | e8 => e7
    | e9 => e6
    | e10 => e5
    | e11 => e4
    | e12 => e3
    | e13 => e2
    | e14 => e1
    | e15 => e0

def times : F16 → F16 → F16
  | e0 => fun x => match x with
    | e0 => e0
    | e1 => e0
    | e2 => e0
    | e3 => e0
    | e4 => e0
    | e5 => e0
    | e6 => e0
    | e7 => e0
    | e8 => e0
    | e9 => e0
    | e10 => e0
    | e11 => e0
    | e12 => e0
    | e13 => e0
    | e14 => e0
    | e15 => e0
  | e1 => fun x => match x with
    | e0 => e0
    | e1 => e1
    | e2 => e2
    | e3 => e3
    | e4 => e4
    | e5 => e5
    | e6 => e6
    | e7 => e7
    | e8 => e8
    | e9 => e9
    | e10 => e10
    | e11 => e11
    | e12 => e12
    | e13 => e13
    | e14 => e14
    | e15 => e15
  | e2 => fun x => match x with
    | e0 => e0
    | e1 => e2
    | e2 => e4
    | e3 => e6
    | e4 => e8
    | e5 => e10
    | e6 => e12
    | e7 => e14
    | e8 => e3
    | e9 => e1
    | e10 => e7
    | e11 => e5
    | e12 => e11
    | e13 => e9
    | e14 => e15
    | e15 => e13
  | e3 => fun x => match x with
    | e0 => e0
    | e1 => e3
    | e2 => e6
    | e3 => e5
    | e4 => e12
    | e5 => e15
    | e6 => e10
    | e7 => e9
    | e8 => e11
    | e9 => e8
    | e10 => e13
    | e11 => e14
    | e12 => e7
    | e13 => e4
    | e14 => e1
    | e15 => e2
  | e4 => fun x => match x with
    | e0 => e0
    | e1 => e4
    | e2 => e8
    | e3 => e12
    | e4 => e3
    | e5 => e7
    | e6 => e11
    | e7 => e15
    | e8 => e6
    | e9 => e2
    | e10 => e14
    | e11 => e10
    | e12 => e5
    | e13 => e1
    | e14 => e13
    | e15 => e9
  | e5 => fun x => match x with
    | e0 => e0
    | e1 => e5
    | e2 => e10
    | e3 => e15
    | e4 => e7
    | e5 => e2
    | e6 => e13
    | e7 => e8
    | e8 => e14
    | e9 => e11
    | e10 => e4
    | e11 => e1
    | e12 => e9
    | e13 => e12
    | e14 => e3
    | e15 => e6
  | e6 => fun x => match x with
    | e0 => e0
    | e1 => e6
    | e2 => e12
    | e3 => e10
    | e4 => e11
    | e5 => e13
    | e6 => e7
    | e7 => e1
    | e8 => e5
    | e9 => e3
    | e10 => e9
    | e11 => e15
    | e12 => e14
    | e13 => e8
    | e14 => e2
    | e15 => e4
  | e7 => fun x => match x with
    | e0 => e0
    | e1 => e7
    | e2 => e14
    | e3 => e9
    | e4 => e15
    | e5 => e8
    | e6 => e1
    | e7 => e6
    | e8 => e13
    | e9 => e10
    | e10 => e3
    | e11 => e4
    | e12 => e2
    | e13 => e5
    | e14 => e12
    | e15 => e11
  | e8 => fun x => match x with
    | e0 => e0
    | e1 => e8
    | e2 => e3
    | e3 => e11
    | e4 => e6
    | e5 => e14
    | e6 => e5
    | e7 => e13
    | e8 => e12
    | e9 => e4
    | e10 => e15
    | e11 => e7
    | e12 => e10
    | e13 => e2
    | e14 => e9
    | e15 => e1
  | e9 => fun x => match x with
    | e0 => e0
    | e1 => e9
    | e2 => e1
    | e3 => e8
    | e4 => e2
    | e5 => e11
    | e6 => e3
    | e7 => e10
    | e8 => e4
    | e9 => e13
    | e10 => e5
    | e11 => e12
    | e12 => e6
    | e13 => e15
    | e14 => e7
    | e15 => e14
  | e10 => fun x => match x with
    | e0 => e0
    | e1 => e10
    | e2 => e7
    | e3 => e13
    | e4 => e14
    | e5 => e4
    | e6 => e9
    | e7 => e3
    | e8 => e15
    | e9 => e5
    | e10 => e8
    | e11 => e2
    | e12 => e1
    | e13 => e11
    | e14 => e6
    | e15 => e12
  | e11 => fun x => match x with
    | e0 => e0
    | e1 => e11
    | e2 => e5
    | e3 => e14
    | e4 => e10
    | e5 => e1
    | e6 => e15
    | e7 => e4
    | e8 => e7
    | e9 => e12
    | e10 => e2
    | e11 => e9
    | e12 => e13
    | e13 => e6
    | e14 => e8
    | e15 => e3
  | e12 => fun x => match x with
    | e0 => e0
    | e1 => e12
    | e2 => e11
    | e3 => e7
    | e4 => e5
    | e5 => e9
    | e6 => e14
    | e7 => e2
    | e8 => e10
    | e9 => e6
    | e10 => e1
    | e11 => e13
    | e12 => e15
    | e13 => e3
    | e14 => e4
    | e15 => e8
  | e13 => fun x => match x with
    | e0 => e0
    | e1 => e13
    | e2 => e9
    | e3 => e4
    | e4 => e1
    | e5 => e12
    | e6 => e8
    | e7 => e5
    | e8 => e2
    | e9 => e15
    | e10 => e11
    | e11 => e6
    | e12 => e3
    | e13 => e14
    | e14 => e10
    | e15 => e7
  | e14 => fun x => match x with
    | e0 => e0
    | e1 => e14
    | e2 => e15
    | e3 => e1
    | e4 => e13
    | e5 => e3
    | e6 => e2
    | e7 => e12
    | e8 => e9
    | e9 => e7
    | e10 => e6
    | e11 => e8
    | e12 => e4
    | e13 => e10
    | e14 => e11
    | e15 => e5
  | e15 => fun x => match x with
    | e0 => e0
    | e1 => e15
    | e2 => e13
    | e3 => e2
    | e4 => e9
    | e5 => e6
    | e6 => e4
    | e7 => e11
    | e8 => e1
    | e9 => e14
    | e10 => e12
    | e11 => e3
    | e12 => e8
    | e13 => e7
    | e14 => e5
    | e15 => e10

def reciprocal : F16 → F16
  | e0 => e0
  | e1 => e1
  | e2 => e9
  | e3 => e14
  | e4 => e13
  | e5 => e11
  | e6 => e7
  | e7 => e6
  | e8 => e15
  | e9 => e2
  | e10 => e12
  | e11 => e5
  | e12 => e10
  | e13 => e4
  | e14 => e3
  | e15 => e8

def parity : F16 → Bool
  | e0 => false
  | e1 => true
  | e2 => false
  | e3 => true
  | e4 => false
  | e5 => true
  | e6 => false
  | e7 => true
  | e8 => false
  | e9 => true
  | e10 => false
  | e11 => true
  | e12 => false
  | e13 => true
  | e14 => false
  | e15 => true

def exponent : F16 → F16 → Fin 4
  | e0 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 0
    | e3 => 0
    | e4 => 0
    | e5 => 0
    | e6 => 0
    | e7 => 0
    | e8 => 0
    | e9 => 0
    | e10 => 0
    | e11 => 0
    | e12 => 0
    | e13 => 0
    | e14 => 0
    | e15 => 0
  | e1 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 0
    | e3 => 1
    | e4 => 1
    | e5 => 2
    | e6 => 1
    | e7 => 2
    | e8 => 0
    | e9 => 1
    | e10 => 2
    | e11 => 3
    | e12 => 1
    | e13 => 2
    | e14 => 3
    | e15 => 0
  | e2 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 0
    | e3 => 0
    | e4 => 0
    | e5 => 0
    | e6 => 2
    | e7 => 2
    | e8 => 1
    | e9 => 3
    | e10 => 1
    | e11 => 3
    | e12 => 1
    | e13 => 3
    | e14 => 3
    | e15 => 1
  | e3 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 0
    | e3 => 1
    | e4 => 1
    | e5 => 2
    | e6 => 3
    | e7 => 0
    | e8 => 1
    | e9 => 0
    | e10 => 3
    | e11 => 2
    | e12 => 2
    | e13 => 1
    | e14 => 2
    | e15 => 1
  | e4 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 1
    | e3 => 1
    | e4 => 0
    | e5 => 2
    | e6 => 1
    | e7 => 3
    | e8 => 1
    | e9 => 1
    | e10 => 2
    | e11 => 2
    | e12 => 3
    | e13 => 1
    | e14 => 0
    | e15 => 2
  | e5 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 1
    | e3 => 2
    | e4 => 1
    | e5 => 0
    | e6 => 2
    | e7 => 1
    | e8 => 1
    | e9 => 2
    | e10 => 0
    | e11 => 1
    | e12 => 0
    | e13 => 3
    | e14 => 3
    | e15 => 2
  | e6 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 1
    | e3 => 1
    | e4 => 0
    | e5 => 2
    | e6 => 3
    | e7 => 1
    | e8 => 0
    | e9 => 2
    | e10 => 1
    | e11 => 3
    | e12 => 2
    | e13 => 2
    | e14 => 1
    | e15 => 1
  | e7 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 1
    | e3 => 2
    | e4 => 1
    | e5 => 0
    | e6 => 0
    | e7 => 3
    | e8 => 0
    | e9 => 3
    | e10 => 3
    | e11 => 2
    | e12 => 3
    | e13 => 0
    | e14 => 0
    | e15 => 1
  | e8 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 0
    | e3 => 2
    | e4 => 1
    | e5 => 1
    | e6 => 1
    | e7 => 3
    | e8 => 0
    | e9 => 0
    | e10 => 2
    | e11 => 0
    | e12 => 3
    | e13 => 3
    | e14 => 1
    | e15 => 3
  | e9 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 0
    | e3 => 3
    | e4 => 0
    | e5 => 1
    | e6 => 0
    | e7 => 3
    | e8 => 0
    | e9 => 1
    | e10 => 0
    | e11 => 3
    | e12 => 2
    | e13 => 3
    | e14 => 2
    | e15 => 1
  | e10 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 0
    | e3 => 2
    | e4 => 1
    | e5 => 1
    | e6 => 3
    | e7 => 1
    | e8 => 1
    | e9 => 3
    | e10 => 3
    | e11 => 3
    | e12 => 0
    | e13 => 2
    | e14 => 0
    | e15 => 0
  | e11 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 0
    | e3 => 3
    | e4 => 0
    | e5 => 1
    | e6 => 2
    | e7 => 1
    | e8 => 1
    | e9 => 0
    | e10 => 1
    | e11 => 2
    | e12 => 3
    | e13 => 2
    | e14 => 1
    | e15 => 2
  | e12 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 1
    | e3 => 3
    | e4 => 1
    | e5 => 3
    | e6 => 2
    | e7 => 2
    | e8 => 1
    | e9 => 1
    | e10 => 0
    | e11 => 2
    | e12 => 2
    | e13 => 0
    | e14 => 1
    | e15 => 1
  | e13 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 1
    | e3 => 0
    | e4 => 0
    | e5 => 3
    | e6 => 1
    | e7 => 2
    | e8 => 1
    | e9 => 2
    | e10 => 2
    | e11 => 1
    | e12 => 1
    | e13 => 0
    | e14 => 2
    | e15 => 3
  | e14 => fun x => match x with
    | e0 => 0
    | e1 => 0
    | e2 => 1
    | e3 => 3
    | e4 => 1
    | e5 => 3
    | e6 => 0
    | e7 => 0
    | e8 => 0
    | e9 => 2
    | e10 => 3
    | e11 => 3
    | e12 => 1
    | e13 => 1
    | e14 => 2
    | e15 => 0
  | e15 => fun x => match x with
    | e0 => 0
    | e1 => 1
    | e2 => 1
    | e3 => 0
    | e4 => 0
    | e5 => 3
    | e6 => 3
    | e7 => 0
    | e8 => 0
    | e9 => 3
    | e10 => 1
    | e11 => 2
    | e12 => 0
    | e13 => 1
    | e14 => 3
    | e15 => 2

instance : Zero F16 := ⟨e0⟩
instance : One F16 := ⟨e1⟩
instance : Neg F16 := ⟨id⟩
instance : Add F16 := ⟨plus⟩
instance : Mul F16 := ⟨times⟩
instance : Inv F16 := ⟨reciprocal⟩

set_option maxHeartbeats 8000000 in
instance : Field F16 where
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

set_option maxHeartbeats 12000000 in
lemma phase_table : ∀ t x y : F16, exponent t (x+y) =
    exponent t x + exponent t y + if parity (t*x*y) then 2 else 0 := by
  decide +kernel

instance : System F16 where
  twice := by decide +kernel
  c x := paritySign (parity x)
  zero_c := by rfl
  add_c x y := by
    have h : ∀ x y : F16, parity (x+y) = (parity x ^^ parity y) := by decide +kernel
    rw [h,parity_add]
  nontrivial := ⟨e1,by rfl⟩
  q t x := root4 (exponent t x)
  zero_q t := by cases t <;> rfl
  add_q t x y := by rw [phase_table,root_add]

@[simp] lemma dimension : dim F16 = 16 := by
  rw [dim,show Fintype.card F16 = 16 by decide +kernel]
  norm_num

theorem sum_all {M : Type} [AddCommMonoid M] (f : F16 → M) :
    ∑ x, f x = f e0 + f e1 + f e2 + f e3 + f e4 + f e5 + f e6 + f e7 + f e8 + f e9 + f e10 + f e11 + f e12 + f e13 + f e14 + f e15 := by
  have h : (Finset.univ : Finset F16) = {e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15} := by decide +kernel
  rw [h]
  simp [add_comm,add_left_comm]

end F16
end Spread
