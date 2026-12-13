module

public import Spread.Product

/-! A cubic transform of binary Kloosterman sums. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

def beta (h z : K) := 1+z+h/z
def cubic (h : K) := ∑ z ∈ nz K, c (beta h z) * kl (z * (beta h z)^3)

omit [Fintype K] [DecidableEq K] in
lemma beta_zero {z : K} (hz : z ≠ 0) (k : K) :
    beta (k*(k+1)) z = 0 ↔ z=k ∨ z=k+1 := by
  rw [show beta (k*(k+1)) z = (z+k)*(z+(k+1))/z by
    unfold beta; field_simp;bin_ring]
  simp [div_eq_zero_iff,hz]

lemma count_beta {k : K} (hk : k ∈ good K) :
    (∑ z ∈ nz K, if beta (k*(k+1)) z = 0 then dim K else 0) = 2*dim K := by
  have k0 := (mem_good.mp hk).1
  have e (z : K) (hz : z ∈ nz K) :
      (if beta (k*(k+1)) z = 0 then dim K else 0) =
      (if z=k then dim K else 0) + (if z=k+1 then dim K else 0) := by
    simp only [beta_zero (mem_nz.mp hz)]
    by_cases h : z=k
    · simp [h]
    simp [h]
  rw [sum_congr rfl e,sum_add_distrib,sum_ite_eq',sum_ite_eq',
    ite_eq_left (mem_nz.mpr k0),ite_eq_left (mem_nz.mpr (mem_good.mp (plus_good hk)).1)]
  ring

variable [Canonical K]

lemma beta_sum (h : K) {z : K} (hz : z ≠ 0) :
    ∑ t ∈ nz K, c (beta h z * (1+z*t^2+1/t)) =
      c (beta h z)*kl (z * (beta h z)^3) + if beta h z=0 then dim K else 0 := by
  let b := beta h z
  have e (t : K) : c (b * (1+z*t^2+1/t)) =
      c b * c ((z*b)*t^2+b^2/t^2) := by
    rw [c_add _ (b^2/t^2),←div_pow,frob,←c_add,←c_add]
    congr 1
    rw [mul_add,mul_add,mul_one]
    ring
  change (∑ t ∈ nz K, c (b*(1+z*t^2+1/t))) = c b * kl (z*b^3) +
    if b=0 then dim K else 0
  simp_rw [e,←mul_sum]
  rw [sq_nz (fun t => c ((z*b)*t+b^2/t)),kl_any,show z*b*b^2=z*b^3 by ring]
  by_cases hb : b=0
  · simp [hb]
  simp [hb,hz]

omit [Fintype K] [DecidableEq K] in
lemma beta_swap {h z t : K} (hz : z ≠ 0) (ht : t ≠ 0) :
    c (beta h z * (1+z*t^2+1/t)) =
      c (1+h*t^2+1/t^2) * c ((t+1)^3/t*z+h*(1+1/t)/z) := by
  have g : beta h z * (1+z*t^2+1/t) =
      (1+h*t^2+1/t)+((t+1)^3/t*z+h*(1+1/t)/z)+(z*t)^2+z*t := by
    unfold beta
    field_simp
    bin_ring
  rw [g,add_assoc _ ((z*t)^2),c_add,AS_char,mul_one,c_add,c_add _ (1/t),
    c_add _ (1/t^2),show 1/t^2=(1/t)^2 by rw [div_pow,one_pow],frob]

lemma beta_inner (h : K) {t : K} (ht : t ≠ 0) :
    ∑ z ∈ nz K, c (beta h z * (1+z*t^2+1/t)) =
      c (1:K) * (∑ y ∈ nz K, c (h*t^2+1/(t^2)+y+h*(t^2+1/(t^2))/y)) +
      if t=1 then dim K*c h else 0 := by
  have e (z : K) (hz : z ∈ nz K) := beta_swap (h:=h) (mem_nz.mp hz) ht
  rw [sum_congr rfl e,←mul_sum,kl_any]
  have p : (t+1)^3/t*(h*(1+1/t))=h*(t^2+1/t^2) := by
    field_simp;bin_ring
  have g : ((t+1)^3/t=0 ∧ h*(1+1/t)=0) ↔ t=1 := by
    by_cases ht1 : t=1
    · simp [ht1]
    simp [div_eq_zero_iff,ht,ht1]
  have j (y : K) : c (h*t^2+1/t^2+y+h*(t^2+1/t^2)/y) =
      c (h*t^2+1/t^2)*c (y+h*(t^2+1/t^2)/y) := by rw [←c_add,add_assoc]
  simp only [p,g,j,←mul_sum,add_assoc (1:K),c_add (1:K)]
  change c (1:K) * c (h*t^2+1/t^2) * (kl (h*(t^2+1/t^2)) +
    (if t=1 then dim K else 0)) = c (1:K)*(c (h*t^2+1/t^2) * kl (h*(t^2+1/t^2))) + _
  by_cases h1 : t=1
  · subst t; simp [c_add];linear_combination dim K*c h*c_sq (1:K)
  simp only [ite_eq_right h1,add_zero,mul_assoc]

lemma cubic_link {k : K} (hk : k ∈ good K) :
    cubic (k*(k+1)) + dim K = c (1:K) * doubleL (k*(k+1)) := by
  let h := k*(k+1)
  have hc : c h = 1 := by rw [show h = k^2+k by unfold h;ring,AS_char]
  have e : (∑ z ∈ nz K, ∑ t ∈ nz K, c (beta h z*(1+z*t^2+1/t))) =
      cubic h + 2*dim K := by
    rw [sum_congr rfl (fun z hz => beta_sum h (mem_nz.mp hz)),sum_add_distrib,
      show (∑ z ∈ nz K, if beta h z=0 then dim K else 0) = 2*dim K from count_beta hk]
    rfl
  rw [sum_comm,sum_congr rfl (fun t ht => beta_inner h (mem_nz.mp ht)),
    hc,mul_one,sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left (mem_nz.mpr one_ne_zero),
    sq_nz (fun r => ∑ y ∈ nz K, c (h*r+1/r+y+h*(r+1/r)/y))] at e
  change cubic h + dim K = c (1:K)*doubleL h
  unfold doubleL
  linarith

theorem cubic_square {k : K} (hk : k ∈ good K) :
    cubic (k*(k+1)) = dim K + c (1:K) * (kl (k^3*(k+1))^2 - dim K) := by
  have e := cubic_link hk
  rw [L_square hk] at e
  linear_combination e + 2*dim K*c_sq (1:K)

end Spread.NT
