module

public import Spread.Walsh
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FinCases

/-! Checking the character and fourth roots of unity by finite tables. -/
@[expose] public section
noncomputable section
namespace Spread
open Complex (I)

def paritySign (p : Bool) : ℝ := if p then -1 else 1
def root4 (j : Fin 4) : ℂ := ![1,I,-1,-I] j

theorem parity_add (a b : Bool) :
    paritySign (a ^^ b) = paritySign a * paritySign b := by
  cases a <;> cases b <;> norm_num [paritySign]
theorem root_add (a b : Fin 4) (e : Bool) :
    root4 (a+b+(if e then 2 else 0)) = root4 a * root4 b * paritySign e := by
  fin_cases a <;> fin_cases b <;> cases e <;>
    norm_num [root4,paritySign,Fin.reduceFinMk,Complex.I_mul_I]

end Spread
