module

public import Spread.Cubic
public import Spread.Surface

/-! Closed formula on every nonidentity fibre. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

def piece (h z : K) := c (beta h z) * kl (z*(beta h z)^3)

lemma ordinary {u k : K} (hu : u ∈ good K) (hk : k ∈ good K) (huk : u ≠ k) :
    layer ((k+1)/k) u = piece (k*(k+1)) (k*(k+1)/(u+k)) - 2 := by
  have k0 := (mem_good.mp hk).1
  have k1 := (mem_good.mp (plus_good hk)).1
  have u0 := (mem_good.mp hu).1
  have u1 := (mem_good.mp (plus_good hu)).1
  have hh := mul_ne_zero k0 k1
  have tk : u+k ≠ 0 := mt add_iff.mp huk
  let z := k*(k+1)/(u+k)
  let r := k+z
  let d := ((k+1)/k+1)*u
  have dn : d = u/k := by unfold d;field_simp;bin_ring
  have d0 : d ≠ 0 := by rw [dn]; exact div_ne_zero u0 k0
  have ha : 1+d ≠ 0 := by
    rw [dn,ne_eq,add_iff,eq_comm,div_eq_iff k0,one_mul];exact huk
  have hr : r*(1+d)=u+1 := by rw [dn]; unfold r z;field_simp;bin_ring
  have rg : r ∈ good K := by
    rw [mem_good]
    refine ⟨fun e => u1 (by rw [←hr,e,zero_mul]),fun e => ?_⟩
    rw [e,one_mul,dn,add_comm 1,add_left_inj,div_eq_iff k0] at hr
    exact k1 ((mul_eq_zero.mp
      (show u*(k+1)=0 by rw [mul_add,mul_one,←hr,twice])).resolve_left u0)
  have g : d*r = beta (k*(k+1)) z := by
    rw [dn];unfold beta r z
    field_simp
    bin_ring
  have p : r*(r+1)=z*beta (k*(k+1)) z := by
    have z0 : z ≠ 0 := div_ne_zero hh tk
    unfold r beta
    field_simp
    bin_ring
  rw [layer_cell hu _ rg ha hr]
  change c (d*r)*kl ((d*r)^2*(r*(r+1)))+(if d=0 then dim K else 0)-2 =
    piece (k*(k+1)) z - 2
  rw [g,ite_eq_right d0,add_zero,p,piece,
    show (beta (k*(k+1)) z)^2*(z*beta (k*(k+1)) z)=z*(beta (k*(k+1)) z)^3 by ring]

def pull (k u : K) := if u=k then 0 else piece (k*(k+1)) (k*(k+1)/(u+k))

lemma pull_sum {k : K} (hk : k ∈ good K) :
    ∑ u ∈ good K, pull k u = cubic (k*(k+1)) + 2 := by
  have k0 := (mem_good.mp hk).1
  have k1 := (mem_good.mp (plus_good hk)).1
  have hh := mul_ne_zero k0 k1
  have e : ∑ u, pull k u = cubic (k*(k+1)) := by
    rw [←shift k (pull k),split_zero]
    rw [show pull k (0+k) = 0 by simp [pull],zero_add]
    change _ = ∑ z ∈ nz K, piece (k*(k+1)) z
    rw [←div_nz hh (piece (k*(k+1)))]
    refine sum_congr rfl fun t ht => ?_
    simp [pull,mem_nz.mp ht]
  have q0 : pull k 0 = -1 := by
    rw [pull,ite_eq_right (Ne.symm k0),zero_add,mul_div_cancel_left₀ _ k0,piece,
      (beta_zero k1 k).mpr (Or.inr rfl)]
    norm_num
  have q1 : pull k 1 = -1 := by
    rw [pull,ite_eq_right (Ne.symm (mem_good.mp hk).2),add_comm 1,
      mul_div_cancel_right₀ _ k1,piece,(beta_zero k0 k).mpr (Or.inl rfl)]
    norm_num
  rw [split_good,q0,q1] at e
  linarith

variable [Canonical K]
lemma surface_cubic {k : K} (hk : k ∈ good K) :
    surface ((k+1)/k) = 6-dim K + cubic (k*(k+1)) := by
  have e (u : K) (hu : u ∈ good K) : layer ((k+1)/k) u =
      pull k u - 2 + (if u=k then dim K else 0) := by
    by_cases h : u=k
    · subst u
      rw [special_layer hk,pull,ite_eq_left rfl,ite_eq_left rfl]
      ring
    rw [ordinary hu hk h,pull,ite_eq_right h,ite_eq_right h,add_zero]
  rw [surface,sum_congr rfl e,sum_add_distrib,sum_sub_distrib,
    pull_sum hk,good_const,sum_ite_eq',ite_eq_left hk]
  ring

theorem surface_square {k : K} (hk : k ∈ good K) :
    surface ((k+1)/k) = 6+c (1:K)*(kl (k^3*(k+1))^2-dim K) := by
  rw [surface_cubic hk,cubic_square hk]
  ring

end Spread.NT
