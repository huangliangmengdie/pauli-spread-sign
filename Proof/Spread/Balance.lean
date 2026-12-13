module

public import Spread.Symmetries
public import Spread.Involution

/-! Two Parseval identities, one additive and one multiplicative.
All cardinalities here are real. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Tor

def allowance (q n A z : ℝ) := 2*n^4/q^2 * (n*z-A^2)
def target (q e : ℝ) :=
  q*energyB q e+(q-1)+e*offsetS q e*(-e*q-2)+e*offsetU q*(e*q)+
    (q/2-1)*(offsetS q e)^2+q/2*(offsetU q)^2

lemma allowance_mono {q n A x y : ℝ} (hn : 0 ≤ n) (h : x ≤ y) :
    allowance q n A x ≤ allowance q n A y := by
  unfold allowance
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left h hn) _)
    (by positivity)

lemma allowance_eq {q n A z V : ℝ} (hq : q ≠ 0) (hn : n ≠ 0)
    (e : A^2 + (q/(2*n^2))^2*V = n*z) : allowance q n A z = V/2 := by
  rw [allowance,←e,add_sub_cancel_left]
  field_simp

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K]

def powS (K : Type) [Field K] [Fintype K] [DecidableEq K] [System K] :=
  ∑ ρ : MC K, splitW ρ ^ 2

theorem split_plancherel :
    allowance (dim K) (N K) (meanS (dim K) (c (1:K))) (powS K) =
      (∑ k ∈ good K, (c (1:K)*X (k^2+k)+offsetS (dim K) (c (1:K)))^2)/2 := by
  apply allowance_eq (dim_pos K).ne' (N_ne K)
  have e := dual_parseval (splitW (K:=K))
  rw [orderS,split_good,synth_nonunit splitW (show ¬IsUnit (0:K) by simp),
    map_zero,zero_add,synth_one,split_mean,Complex.normSq_ofReal,←sq,
    ←g_change (fun x => Complex.normSq (synth splitW x))] at e
  have h (k : K) (hk : k ∈ good K) : Complex.normSq (synth splitW (phi k)) =
      (dim K/(2*N K^2))^2*(c (1:K)*X (k^2+k)+offsetS (dim K) (c (1:K)))^2 := by
    rw [split_value hk,Complex.normSq_ofReal,←sq,mul_pow]
  rw [sum_congr rfl h,←mul_sum] at e
  exact e

variable [Twist K]

def powU (K : Type) [Field K] [Fintype K] [DecidableEq K] [System K] [Twist K] [Canonical K] :=
  ∑ ρ : TC K, torusW ρ ^ 2

theorem torus_plancherel :
    allowance (dim K) (M K) (meanU (dim K)) (powU K) =
      (∑ k : K, (c (1:K)*X (Q k)+offsetU (dim K))^2)/2 := by
  apply allowance_eq (dim_pos K).ne' (M_ne K)
  have e := dual_parseval (torusW (K:=K))
  rw [orderU,tor_sum,show (top:Tor K)=1 from rfl,synth_one,torus_mean,
    Complex.normSq_ofReal,←sq] at e
  have h (k : K) : Complex.normSq (synth torusW (pt k)) =
      (dim K/(2*M K^2))^2*(c (1:K)*X (Q k)+offsetU (dim K))^2 := by
    rw [nonsplit_value,Complex.normSq_ofReal,←sq,mul_pow]
  simp only [h,←mul_sum] at e
  exact e

omit [DecidableEq K] [Fintype K] [Canonical K] [Twist K] in
lemma expand_cross (x b : ℝ) :
    (c (1:K)*x+b)^2 = x^2 + (2*c (1:K)*b)*x + b^2 := by
  rw [add_sq,mul_pow,c_sq];ring

lemma offset_torus :
    allowance (dim K) (M K) (meanU (dim K)) (powU K) =
      (∑ k : K, X (Q k)^2)/2 + c (1:K)*offsetU (dim K)*(c (1:K)*dim K) +
      dim K/2 * offsetU (dim K)^2 := by
  rw [torus_plancherel]
  simp only [expand_cross (K:=K),sum_add_distrib,←mul_sum,X_others,sum_const,card_univ,
    nsmul_eq_mul]
  unfold dim;ring

theorem balance :
    target (dim K) (c (1:K)) =
      allowance (dim K) (N K) (meanS (dim K) (c (1:K))) (powS K) +
      allowance (dim K) (M K) (meanU (dim K)) (powU K) := by
  rw [offset_torus,split_plancherel]
  simp only [expand_cross (K:=K),sum_add_distrib,←mul_sum,X_even,good_const]
  unfold target
  have p := joint_energy (K:=K)
  unfold N at p
  linear_combination -p/2

theorem joint_bound {s u : ℝ} (hs : powS K ≤ s) (hu : powU K ≤ u) :
    target (dim K) (c (1:K)) ≤
      allowance (dim K) (N K) (meanS (dim K) (c (1:K))) s +
      allowance (dim K) (M K) (meanU (dim K)) u := by
  rw [balance]
  exact add_le_add (allowance_mono (N_pos K).le hs) (allowance_mono (M_pos K).le hu)

end Spread.NT
