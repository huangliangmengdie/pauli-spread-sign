module

public import Spread.SurfaceSquare
public import Spread.Torus

/-! A single residual function X on the field. Its values on the
Artin--Schreier image and on the other coset enter the two point counts. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K]

def X (h : K) := doubleM h - dim K
def bend (k : K) := c k * kl (k^3*(k+1))

omit [Canonical K] in
lemma X_zero : X (0:K) = 1 - dim K := by
  simp only [X,doubleM,zero_div,add_zero,zero_pow (by decide : 2 ≠ 0),c_add,
    ←mul_sum,nz_char,←sum_mul]
  ring

lemma X_sq (h : K) : X (h^2) = X h := by
  unfold X doubleM
  conv_lhs => rw [←sq_nz (fun x => ∑ y ∈ nz K, c (x+h^2/x+y+(h^2)^2/(x*y)))]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [←sq_nz (fun y => c (x^2+h^2/x^2+y+(h^2)^2/(x^2*y)))]
  simp only [←mul_pow,←div_pow,←CharTwo.add_sq,frob]

omit [Canonical K] in
lemma bend_sq (k : K) : bend k ^ 2 = kl (k^3*(k+1))^2 := by
  rw [bend,mul_pow,c_sq,one_mul]

lemma X_plus {k : K} (hk : k ∈ good K) : X (k^2+k) = bend k ^ 2 - dim K := by
  rw [X,show k^2+k=k*(k+1) by ring,product_square hk,bend_sq]

lemma surface_X {k : K} (hk : k ∈ good K) :
    surface (phi k) = 6+c (1:K)*X (k^2+k) := by
  rw [phi,surface_square hk,X_plus hk,bend_sq]

lemma bend_symm {k : K} (hk : k ∈ good K) : bend (k+1)^2 = bend k^2 := by
  suffices bend (k+1)^2 - dim K = bend k^2 - dim K by linarith
  rw [←X_plus (plus_good hk),←X_plus hk,
    show (k+1)^2+(k+1)=k^2+k by bin_ring]

lemma negative_spectrum {h : K} (hh : h ≠ 0) (hc : c h = -1) :
    doubleL h = X h := by
  rw [X]
  suffices doubleL h - doubleM h = -dim K by linarith
  rw [expandL hh,expandM,←sum_sub_distrib]
  simp_rw [←mul_sub,spec_diff]
  have e (a : K) (x : ℝ) :
      (∑ w, c (h*w) * (if w=a then x else 0)) = c (h*a)*x := by
    simp [mul_ite]
  simp only [mul_add (c _),sum_add_distrib,e,mul_one,mul_zero,c_zero,hc]
  rw [←sum_mul,c_sum,ite_eq_right hh]
  ring

omit [DecidableEq K] [Fintype K] in
lemma beta_ne {h z : K} (hc : c h = -1) (hz : z ≠ 0) : beta h z ≠ 0 := by
  intro e
  rw [beta,add_iff,eq_div_iff hz,show (1+z)*z=z^2+z by ring] at e
  have k := AS_char z
  rw [e,hc] at k;norm_num at k

lemma cubic_other {h : K} (hh : h ≠ 0) (hc : c h = -1) :
    cubic h = c (1:K) * X h - dim K := by
  have a (z : K) (hz : z ∈ nz K) :
      ∑ t ∈ nz K, c (beta h z*(1+z*t^2+1/t)) =
        c (beta h z)*kl (z*(beta h z)^3) := by
    rw [beta_sum h (mem_nz.mp hz),ite_eq_right (beta_ne hc (mem_nz.mp hz)),add_zero]
  have e : (∑ z ∈ nz K, ∑ t ∈ nz K, c (beta h z*(1+z*t^2+1/t))) = cubic h :=
    sum_congr rfl a
  rw [sum_comm,sum_congr rfl (fun t ht => beta_inner h (mem_nz.mp ht)),
    sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left (mem_nz.mpr one_ne_zero),
    sq_nz (fun r => ∑ y ∈ nz K, c (h*r+1/r+y+h*(r+1/r)/y)),hc,mul_neg_one] at e
  rw [←negative_spectrum hh hc]
  exact e.symm

end Spread.NT
