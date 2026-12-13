module

public import Spread.TorusLayer
public import Spread.SurfaceMean

/-! The nonsplit surface gives precisely the other half of X. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Tor
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Twist K] [Canonical K]

theorem tsurface_one : tSurface (1:Tor K) = -dim K*(dim K-1) := by
  simp only [tSurface,t_one,sum_const,card_univ,nsmul_eq_mul,dim];ring

theorem tsurface_X (k : K) : tSurface (pt k) = 2*dim K-c (1:K)*X (Q k) := by
  rw [tSurface,←shift k (fun u => tLayer (pt k) u),split_zero,zero_add,t_special]
  have e (x : K) (hx : x ∈ nz K) : tLayer (pt k) (x+k) = -piece (Q k) (Q k/x) := by
    have h : x+k ≠ k := by simpa using (mem_nz.mp hx)
    rw [t_ordinary h,add_twice]
  rw [sum_congr rfl e,sum_neg_distrib,div_nz (Q_ne k) (piece (Q k))]
  change dim K + -cubic (Q k) = _
  rw [cubic_other (Q_ne k) (Q_char k)]
  ring

theorem tsurface_total : (∑ m : Tor K, tSurface m) = dim K^2 := by
  unfold tSurface tLayer
  rw [sum_comm]
  have e (u : K) :
      (∑ m : Tor K, ∑ v, ∑ w, if pt u*pt v*pt w=m then c (face u v w) else 0) = dim K := by
    rw [sum_comm]
    have p (v : K) :
        (∑ m : Tor K, ∑ w, if pt u*pt v*pt w=m then c (face u v w) else 0) =
          if v=u+1 then dim K else 0 := by
      rw [sum_comm]
      simp only [Fintype.sum_ite_eq,face_all]
    simp only [p,Fintype.sum_ite_eq']
  simp only [e,sum_const,card_univ,nsmul_eq_mul,dim,sq]

lemma tsurface_sq (x : Tor K) : tSurface (x^2) = tSurface x := by
  cases x with
  | top => change tSurface ((1:Tor K)^2) = tSurface 1;rw [one_pow]
  | pt k =>
    rw [pt_sq,tsurface_X,tsurface_X,show Q (k^2+nu)=(Q k)^2 by unfold Q;bin_ring,X_sq]

lemma X_others : ∑ k : K, X (Q k) = c (1:K)*dim K := by
  have h := tsurface_total (K:=K)
  rw [tor_sum,show top = (1:Tor K) from rfl,tsurface_one] at h
  simp only [tsurface_X,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum] at h
  change -dim K*(dim K-1)+(dim K*(2*dim K)-c (1:K)*∑ k, X (Q k))=dim K^2 at h
  rcases sign (1:K) with e|e <;> rw [e] at h ⊢ <;> linarith

omit [Twist K] in
lemma X_even : ∑ k ∈ good K, X (k^2+k) = -c (1:K)*dim K-2 := by
  have h := surface_total (K:=K)
  rw [split_one,surface_one,←g_change surface,sum_congr rfl (fun k hk => surface_X hk),
    sum_add_distrib,good_const,←mul_sum] at h
  rcases sign (1:K) with e|e <;> rw [e] at h ⊢ <;> linarith

def energyB (q e : ℝ) := q^2 - (2+e)*q - 2

omit [Twist K] in
lemma bend_energy : ∑ k ∈ good K, bend k ^ 2 = energyB (dim K) (c (1:K)) := by
  have h := X_even (K:=K)
  rw [sum_congr rfl (fun _ hk => X_plus hk),sum_sub_distrib,good_const] at h
  unfold energyB;linarith

end Spread.NT
