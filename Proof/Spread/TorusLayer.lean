module

public import Spread.TorusMoments
public import Spread.Complement

/-! In the nonsplit calculation the hyperbolas have no missing finite
points. Their nonzero right hand sides are anisotropic norms. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Tor
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Twist K] [Canonical K]

omit [Fintype K] in
lemma tcondition {m : Tor K} {u r : K} (e : (pt u)⁻¹*m=pt r) (v w : K) :
    pt u * pt v * pt w = m ↔ (v+r)*(w+r)=Q r := by
  rw [mul_assoc,←eq_inv_mul_iff_mul_eq,e,pt_eq,←add_iff (x:=(v+r)*(w+r))]
  rw [show (v+r)*(w+r)+Q r=v*w+r*(v+w)+r+nu by unfold Q;bin_ring]

omit [Fintype K] [DecidableEq K] [Canonical K] in
lemma tface {v w r : K} (e : (v+r)*(w+r)=Q r) (u : K) :
    c (face u v w) = -(c (r+u+1)*c ((r+u+1)*(v+r)+(r+u+1)*(w+r))) := by
  have p : face u v w =
      nu+((r+u+1)+((r+u+1)*(v+r)+(r+u+1)*(w+r))) := by
    have a : face u v w =
        nu+((r+u+1)+((r+u+1)*(v+r)+(r+u+1)*(w+r))) + ((v+r)*(w+r)+Q r) := by
      unfold face Q;bin_ring
    rw [a,e,twice,add_zero]
  rw [p,c_add,trace_nu,c_add,neg_one_mul]

lemma tlayer_norm {m : Tor K} {u r : K} (e : (pt u)⁻¹*m=pt r) :
    tLayer m u =
      -(c (r+u+1)*∑ y ∈ nz K, c ((r+u+1)*y+((r+u+1)*Q r)/y)) := by
  let f (v w : K) := if pt u*pt v*pt w=m then c (face u v w) else 0
  change (∑ v, ∑ w, f v w) = _
  rw [←shift r (fun v => ∑ w, f v w),split_zero]
  have a : (∑ w, f (0+r) w) = 0 := by
    simp only [f,tcondition e,zero_add,twice,zero_mul,ite_eq_right (Ne.symm (Q_ne r)),sum_const_zero]
  rw [a,zero_add,mul_sum,←sum_neg_distrib]
  refine sum_congr rfl fun y hy => ?_
  have yn := mem_nz.mp hy
  rw [←shift r (fun w => f (y+r) w)]
  simp only [f,tcondition e,add_twice,single_cell yn,Fintype.sum_ite_eq']
  have b : (y+r+r)*(Q r/y+r+r)=Q r := by
    rw [add_twice,add_twice,mul_div_cancel₀ _ yn]
  rw [tface b,add_twice,add_twice,mul_div_assoc]

lemma t_one (u : K) : tLayer (1:Tor K) u = -(dim K-1) := by
  rw [tlayer_norm (show (pt u)⁻¹*(1:Tor K)=pt (u+1) by rw [mul_one,flipT]),
    show u+1+u+1=0 by bin_ring]
  simp only [c_zero,zero_mul,zero_div,add_zero,nz_const,one_mul,mul_one]

lemma t_special (k : K) : tLayer (pt k) k = dim K := by
  have h (v w : K) : pt k*pt v*pt w=pt k ↔ w=v+1 := by
    rw [mul_assoc,mul_eq_left,←inv_eq_iff_mul_eq_one,flipT,pt.injEq,eq_comm]
  have e (v : K) : c (face k v (v+1)) = 1 := by
    rw [show face k v (v+1)=v^2+v by unfold face;bin_ring,AS_char]
  simp only [tLayer,h,Fintype.sum_ite_eq',e,sum_const,card_univ,nsmul_eq_mul,mul_one,dim]

lemma t_ordinary {k u : K} (hu : u ≠ k) :
    tLayer (pt k) u = -piece (Q k) (Q k/(u+k)) := by
  let z := Q k/(u+k)
  let r := k+z
  have hn : u+k ≠ 0 := by simpa using hu
  have zn : z ≠ 0 := div_ne_zero (Q_ne _) hn
  have e : (pt u)⁻¹*pt k=pt r := by
    rw [flipT,pt_mul (show u+1+k+1 ≠ 0 by rwa [show u+1+k+1=u+k by bin_ring]),
      show u+1+k+1=u+k by bin_ring]
    congr 1
    unfold r z Q;field_simp;bin_ring
  have a : r+u+1=beta (Q k) z := by
    rw [beta,show Q k/z=u+k by unfold z;field_simp [Q_ne k]]
    unfold r;ring
  have b : Q r=z*beta (Q k) z := by
    unfold r beta Q;field_simp;bin_ring
  rw [tlayer_norm e,a,kl_scaled (beta_ne (Q_char k) zn),b,
    show beta (Q k) z*(beta (Q k) z*(z*beta (Q k) z))=z*beta (Q k) z^3 by ring]
  rfl

end Spread.NT
