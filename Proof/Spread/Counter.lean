module

public import Spread.Gaussian

/-! An obstruction to the uncorrected formula even with arbitrary
nonnegative weights on the nine rows. All nine corrections are negative. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Counter
open F8 Exact Finset

def input : Word :=
  eight (0,2) (1,0) (1,-1) (1,1) (2,-2) (-2,2) (3,0) (0,0)
def witness := state input 34

def numerators : Rows F8 → F8 → ℤ := nine
  (eight 34 12 (-16) (-6) 8 (-6) (-6) 12)
  (eight 34 (-16) 10 (-6) (-6) 18 8 (-2))
  (eight 34 0 (-14) 14 (-18) (-6) 8 (-8))
  (eight 34 16 (-10) (-6) 6 18 8 2)
  (eight 34 0 14 (-14) 18 6 8 (-8))
  (eight 34 (-16) (-18) 10 10 2 (-4) (-8))
  (eight 34 8 6 (-18) (-2) (-10) 20 14)
  (eight 34 16 18 10 (-10) 2 (-4) 8)
  (eight 34 8 (-6) 18 2 10 20 14)

set_option maxHeartbeats 6000000 in
lemma raw_table : ∀ b x, raw input b x = numerators b x := by decide +kernel

theorem unit : UnitState witness := by
  refine state_unit input (by norm_num) ?_
  rw [raw_table,show numerators none 0 = 34 from rfl]
  norm_num

lemma values (b x) : r witness b x = (numerators b x:ℝ) / 34 := by
  rw [witness,state_r _ (by norm_num),raw_table]

def totals : Rows F8 → ℝ :=
  nine 7072 7716 1086 7716 1086 3366 448 3366 448

set_option maxHeartbeats 2600000 in
theorem row (b : Rows F8) : correction (r witness b) = -totals b/83521 := by
  rw [row_lines _ ((r_zero witness b).trans unit)]
  cases b with
  | none => norm_num [fano,line,values,numerators,totals,nine,eight]
  | some t => cases t <;> norm_num [fano,line,values,numerators,totals,nine,eight]

theorem negative (b : Rows F8) : correction (r witness b) < 0 := by
  rw [row]
  cases b with
  | none => norm_num [totals,nine]
  | some t => cases t <;> norm_num [totals,nine,eight]

theorem total : T witness = -32304/83521 := by
  rw [T,Fintype.sum_option,sum_all]
  norm_num [row,totals,nine,eight]

theorem deficit : G witness = 27408/4913 := by
  rw [G,Fintype.sum_option,sum_all]
  norm_num [magic,sum_all,values,numerators,nine,eight]

theorem no_weights (w : Rows F8 → ℝ) (hw : ∀ b, 0 ≤ w b) (hn : ∃ b, 0 < w b) :
    ∃ v : State, UnitState v ∧ ∑ b, w b * correction (r v b) < 0 := by
  obtain ⟨b,hb⟩ := hn
  refine ⟨witness,unit,sum_neg' (fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw i) (negative i).le) ?_⟩
  exact ⟨b,mem_univ _,mul_neg_of_pos_of_neg hb (negative b)⟩

theorem necessary_constant (a : ℝ)
    (h : ∀ v : State, UnitState v → 0 ≤ T v + a * G v) :
    32304 / (17 * 27408 : ℝ) ≤ a := by
  have p := h witness unit
  rw [total,deficit] at p
  linarith

end Spread.Eight.Counter
