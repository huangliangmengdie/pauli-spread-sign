module

public import Spread.Helleseth

/-! Sum over a translated hyperbola. The two missing affine points
give the constant -2. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

def cell (r d v w : K) :=
  if (v+r)*(w+r) = r*(r+1) then c (d*v*w) else 0

omit [DecidableEq K] [System K] [Fintype K] in
lemma single_cell {a b z : K} (ha : a ≠ 0) :
    a*z=b ↔ z=b/a := by
  rw [eq_div_iff ha,mul_comm]

lemma cell_zero {r : K} (hr : r ∈ good K) (d : K) :
    (∑ w, cell r d 0 w) = 1 := by
  have h (w : K) : (0+r)*(w+r)=r*(r+1) ↔ w=1 := by
    rw [zero_add,mul_right_inj' (mem_good.mp hr).1,add_comm r,add_left_inj]
  simp only [cell,h]
  simp

lemma cell_one {r : K} (hr : r ∈ good K) (d : K) :
    (∑ w, cell r d 1 w) = 1 := by
  have h (w : K) : (1+r)*(w+r)=r*(r+1) ↔ w=0 := by
    rw [add_comm (1:K),mul_comm r,mul_right_inj' (mem_good.mp (plus_good hr)).1,
      add_eq_right]
  simp only [cell,h]
  simp

omit [Fintype K] [DecidableEq K] in
lemma swap_prod (r v w : K) :
    (v+r)*(w+r)=r*(r+1) ↔ v*w+r*(v+w+1)=0 := by
  rw [←add_iff,show (v+r)*(w+r)+r*(r+1)=v*w+r*(v+w+1) by bin_ring]

lemma cell_inside {r v : K} (hr : r ∈ good K) (hv : v ∈ good K) (d : K) :
    ∑ w, cell r d v w = ∑ w ∈ good K, cell r d v w := by
  have e : (v+r)*(0+r)=r*(r+1) ↔ v=1 := by
    rw [zero_add,mul_comm r,mul_left_inj' (mem_good.mp hr).1,add_comm r,add_left_inj]
  have a : (v+r)*(1+r)=r*(r+1) ↔ v=0 := by
    rw [add_comm (1:K),mul_left_inj' (mem_good.mp (plus_good hr)).1,add_eq_right]
  rw [split_good]
  rw [show cell r d v 0 = 0 by exact ite_eq_right (mt e.mp (mem_good.mp hv).2),
      show cell r d v 1 = 0 by exact ite_eq_right (mt a.mp (mem_good.mp hv).1),zero_add,zero_add]

lemma cell_shift {r : K} (hr : r ∈ good K) (d y : K) :
    ∑ w, cell r d (y+r) w =
      if y=0 then 0 else c (d*r) * c ((d*r)*y+(d*r*(r*(r+1)))/y) := by
  have h0 := (mem_good.mp hr).1
  have h1 := (mem_good.mp (plus_good hr)).1
  have p := mul_ne_zero h0 h1
  rw [←shift r (fun w => cell r d (y+r) w)]
  simp only [cell,add_twice]
  by_cases hy : y=0
  · simp [hy,Ne.symm p]
  simp only [single_cell hy,Fintype.sum_ite_eq',ite_eq_right hy]
  rw [←c_add]
  congr 1
  field_simp
  bin_ring

theorem hyperbola {r : K} (hr : r ∈ good K) (d : K) :
    (∑ v ∈ good K, ∑ w ∈ good K, cell r d v w) =
      c (d*r) * kl ((d*r)^2*(r*(r+1))) + (if d=0 then dim K else 0) - 2 := by
  have h0 := (mem_good.mp hr).1
  have e : (∑ v, ∑ w, cell r d v w) =
      c (d*r)*kl ((d*r)^2*(r*(r+1))) + if d=0 then dim K else 0 := by
    rw [←shift r (fun v => ∑ w, cell r d v w)]
    simp_rw [cell_shift hr]
    rw [split_zero]
    simp only [ite_true,zero_add]
    rw [sum_congr rfl (fun y hy => ite_eq_right (mem_nz.mp hy)),←mul_sum,kl_any,
      show d*r*(d*r*(r*(r+1))) = (d*r)^2*(r*(r+1)) by ring]
    by_cases hd : d=0
    · simp [hd]
    simp [hd,h0]
  rw [split_good,cell_zero hr,cell_one hr,
    sum_congr rfl (fun v hv => cell_inside hr hv d)] at e
  linarith

end Spread.NT
