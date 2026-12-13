module

public import Spread.Hyperbola

/-! Fibres of a product of three fractional linear functions. The phase
is symmetric in u,v,w, though its displayed form singles out w. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

def phi (u : K) := (u+1)/u
def face (u v w : K) := (u+1)*(v+1)+w*(u+v+1)
def layer (m u : K) : ℝ :=
  ∑ v ∈ good K, ∑ w ∈ good K,
    if phi u * phi v * phi w=m then c (face u v w) else 0
def surface (m : K) := ∑ u ∈ good K, layer m u

lemma phi_ne {u : K} (hu : u ∈ good K) : phi u ≠ 0 :=
  div_ne_zero (mem_good.mp (plus_good hu)).1 (mem_good.mp hu).1

lemma face_fibre {u v w : K} (hu : u ∈ good K) (hv : v ∈ good K) (hw : w ∈ good K) (m : K) :
    phi u*phi v*phi w=m ↔ face u v w=(m+1)*u*v*w := by
  have u0 := (mem_good.mp hu).1
  have v0 := (mem_good.mp hv).1
  have w0 := (mem_good.mp hw).1
  unfold phi
  rw [div_mul_div_comm,div_mul_div_comm,
    div_eq_iff (mul_ne_zero (mul_ne_zero u0 v0) w0)]
  conv_lhs => rw [←add_iff]
  conv_rhs => rw [←add_iff]
  rw [show (u+1)*(v+1)*(w+1)+m*(u*v*w)=face u v w+(m+1)*u*v*w by
    unfold face;bin_ring]

lemma layer_face {u : K} (hu : u ∈ good K) (m : K) :
    layer m u = ∑ v ∈ good K, ∑ w ∈ good K,
      if (1+(m+1)*u)*(v*w)+(u+1)*(v+w+1)=0 then c ((m+1)*u*v*w) else 0 := by
  refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
  have h : (1+(m+1)*u)*(v*w)+(u+1)*(v+w+1) = face u v w + (m+1)*u*v*w := by
    unfold face
    ring
  simp only [face_fibre hu hv hw,h,add_iff]
  by_cases t : face u v w=(m+1)*u*v*w
  · simp only [t]
  simp only [ite_eq_right t]

lemma layer_cell {u r : K} (hu : u ∈ good K) (m : K) (hr : r ∈ good K)
    (ha : 1+(m+1)*u ≠ 0) (h : r*(1+(m+1)*u)=u+1) :
    layer m u = c ((m+1)*u*r) * kl (((m+1)*u*r)^2*(r*(r+1))) +
      (if (m+1)*u=0 then dim K else 0) - 2 := by
  rw [layer_face hu,←hyperbola hr]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  have e : (1+(m+1)*u)*(v*w)+(u+1)*(v+w+1)=0 ↔ v*w+r*(v+w+1)=0 := by
    rw [←h,show (1+(m+1)*u)*(v*w)+r*(1+(m+1)*u)*(v+w+1)=
      (1+(m+1)*u)*(v*w+r*(v+w+1)) by ring,mul_eq_zero,or_iff_right ha]
  simp only [cell,swap_prod,e]

theorem surface_one : surface (1:K) = (dim K-2)*(dim K-3) := by
  have p (u : K) (hu : u ∈ good K) : layer 1 u=dim K-3 := by
    have e := layer_cell hu 1 (plus_good hu) (by simp) (by simp)
    simp only [twice,zero_mul,c_zero,one_mul,zero_pow (by decide : 2 ≠ 0),kl_zero,
      ite_true] at e
    linarith
  rw [surface,sum_congr rfl p,good_const]

variable [Canonical K]
lemma special_layer {k : K} (hk : k ∈ good K) :
    layer ((k+1)/k) k = dim K-2 := by
  have k0 := (mem_good.mp hk).1
  have k1 := (mem_good.mp (plus_good hk)).1
  have e : ((k+1)/k+1)*k=1 := by field_simp;bin_ring
  have p (v : K) (hv : v ∈ good K) :
      (∑ w ∈ good K, if (1+((k+1)/k+1)*k)*(v*w)+(k+1)*(v+w+1)=0
          then c (((k+1)/k+1)*k*v*w) else 0) = 1 := by
    have g (w : K) : v+w+1=0 ↔ w=v+1 := by
      rw [show v+w+1=w+(v+1) by ring,add_iff]
    simp only [e,twice,zero_mul,zero_add,one_mul,mul_eq_zero,or_iff_right k1,g]
    rw [sum_ite_eq',ite_eq_left (plus_good hv),show v*(v+1)=v^2+v by ring,AS_char]
  rw [layer_face hk,sum_congr rfl p,good_const,mul_one]

end Spread.NT
