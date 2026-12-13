module

public import Spread.Transform
public import Spread.F4

/-! The d=4 specialization has one nontrivial square at each of 15
Pauli labels and needs no correction. -/
@[expose] public section
noncomputable section
namespace Spread.Four
open F4 Finset

abbrev State := Vec F4

lemma off0 : ¬ active e0 := by change ¬ (1:ℝ) = -1; norm_num
lemma off2 : ¬ active e2 := by change ¬ (1:ℝ) = -1; norm_num

lemma tile_identity (v : State) (k : F4) :
    folded (tile v k) - plain (tile v k) = 2 * tile v k e1 e3 ^ 2 := by
  have h0 (y) : tile v k e0 y = 0 := by rw [tile_symm,tile_vanish v off0]
  have h2 (y) : tile v k e2 y = 0 := by rw [tile_symm,tile_vanish v off2]
  simp only [folded,plain,sum_all,h0,h2,
    show e0/e1=e0 by rfl,show e0/e3=e0 by rfl,
    show e1/e1=e1 by rfl,show e1/e3=e2 by rfl,
    show e2/e1=e2 by rfl,show e2/e3=e3 by rfl,
    show e3/e1=e3 by rfl,show e3/e3=e1 by rfl,
    tile_vanish v off0,tile_vanish v off2,tile_symm v k e3 e1]
  ring

def squares15 (v : State) :=
  ∑ b, ∑ k ∈ univ.erase (0:F4), tile (chart v b) k e1 e3 ^ 2

theorem certificate {v : State} (hv : UnitState v) :
    2*T v = squares15 v := by
  have h := product_fibres hv
  simp only [dimension,tile_identity,←mul_sum] at h
  have e : squares15 v = ∑ b, ∑ k, tile (chart v b) k e1 e3 ^ 2 := by
    refine sum_congr rfl fun b _ => ?_
    simp
  rw [e]
  linarith only [h]

theorem variance_bound {v : State} (hv : UnitState v) : G v ≤ D v := by
  have h : 0 ≤ squares15 v := by
    unfold squares15
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith only [certificate hv,correction_eq v,h]

end Spread.Four
