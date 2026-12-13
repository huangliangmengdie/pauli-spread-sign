module

public import Spread.Gaussian

/-! The small state used for the extension of degree two over F8. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Small
open F8 Exact Finset

def input : Word := eight (1,-5) (0,-1) (-1,5) (0,-1) (-5,2) (4,-4) (-5,-1) (1,0)
def witness := state input 142

def tab : Rows F8 → F8 → ℤ := nine
  (eight 142 72 (-34) 28 34 (-28) (-34) 28)
  (eight 142 (-66) 4 (-42) (-22) 44 38 (-48))
  (eight 142 (-26) (-104) 44 (-22) (-42) 38 42)
  (eight 142 66 (-38) (-48) 4 42 22 44)
  (eight 142 26 38 (-42) 104 44 22 (-42))
  (eight 142 (-26) (-92) 2 92 (-2) (-92) 2)
  (eight 142 (-18) (-16) (-56) (-16) (-56) 16 56)
  (eight 142 66 22 44 (-38) (-48) 4 42)
  (eight 142 26 (-22) 42 (-38) 42 104 44)
set_option maxHeartbeats 6000000 in
lemma raw_table : ∀ b x, raw input b x = tab b x := by decide +kernel

theorem unit : UnitState witness := by
  refine state_unit input (by norm_num) ?_
  rw [raw_table,show tab none 0 = 142 from rfl]
  norm_num

lemma values (b x) : r witness b x = (tab b x:ℝ) / 142 := by
  rw [witness,state_r _ (by norm_num),raw_table]

theorem vertical_variance : variance (r witness none) = 1701120/25411681 := by
  have h := row_lines (r witness none) ((r_zero witness none).trans unit)
  rw [correction] at h
  have e : variance (r witness none) =
      2 * fano (r witness none) + magic (r witness none) := by linarith
  rw [e]
  norm_num [magic,fano,line,sum_all,values,tab,nine,eight]

set_option maxHeartbeats 6000000 in
theorem total : T witness = -7929114/25411681 := by
  rw [all_lines unit,Fintype.sum_option,sum_all]
  norm_num [fano,line,values,tab,nine,eight]

end Spread.Eight.Small
