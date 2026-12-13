module

public import Spread.Pauli
public import Spread.Multiplicative

/-! Fourier analysis of the multiplicative character quotient. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
open scoped ComplexConjugate
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

def ac (f : Vec K) (l : K) := ∑ u, f u * conj (f (u+l))

omit [DecidableEq K] in
lemma bar_fourier (f : Vec K) (z : K) :
    conj (fourier f z) = fourier (fun x => conj (f x)) z := by
  simp only [fourier,map_sum,map_mul,Complex.conj_ofReal]

lemma parseval (f : Vec K) :
    ∑ z, Complex.normSq (fourier f z) = dim K * ∑ u, Complex.normSq (f u) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,bar_fourier]
  exact fourier_dot _ _

omit [DecidableEq K] in
lemma ac_transform (f : Vec K) (z : K) :
    fourier (ac f) z = (Complex.normSq (fourier f z):ℂ) := by
  rw [←Complex.mul_conj,bar_fourier]
  conv_lhs =>
    unfold ac fourier
    simp only [mul_sum]
    rw [sum_comm]
  rw [fourier,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_assoc (c (z*u):ℂ),mul_left_comm (c (z*u):ℂ),
    ←fourier_shift (fun x => conj (f x)) u z]
  simp only [fourier,mul_sum]
  exact sum_congr rfl fun l _ => by rw [add_comm u l];ring

lemma fourth_ac (f : Vec K) :
    ∑ z, Complex.normSq (fourier f z)^2 =
      dim K * ∑ l, Complex.normSq (ac f l) := by
  simpa only [ac_transform,Complex.normSq_ofReal,sq] using parseval (ac f)

variable {ρ : MC K}
lemma g_change {A : Type} [AddCommMonoid A] (h : K → A) :
    (∑ x ∈ good K, h (phi x)) = ∑ x ∈ good K, h x := by
  have e (x : K) (hx : x ∈ good K) : phi x = x⁻¹+1 := by
    have h0 := (mem_good.mp hx).1
    unfold phi
    field_simp
    ring
  rw [sum_congr rfl (fun x hx => congrArg h (e x hx)),inv_good (fun x => h (x+1)),shift_good]

lemma g_dot (hρ : ρ ≠ 1) : ∑ x, g ρ x * g ρ x = -1 := by
  rw [split_good]
  simp only [g_zero,g_one,zero_mul,zero_add]
  simp only [g,←sq]
  rw [g_change (fun x => ρ x ^ 2),rho_sum_sq hρ]

omit [DecidableEq K] in
lemma Fbar (ρ : MC K) (z : K) :
    conj (fourier (g ρ) z) = (c (z*1):ℂ)*fourier (g ρ) z := by
  rw [bar_fourier,←fourier_shift (g ρ) 1 z]
  simp only [g_flip]

lemma Fzero (hρ : ρ ≠ 1) : fourier (g ρ) (0:K) = -1 := by
  simpa [fourier] using g_sum hρ

lemma Fsum (ρ : MC K) : ∑ z, fourier (g ρ) z = 0 := by
  have h (u : K) : ∑ z, (c (z*u):ℂ)*g ρ u = 0 := by
    rw [←sum_mul,←Complex.ofReal_sum]
    simp_rw [mul_comm _ u,c_sum]
    by_cases e : u=0 <;> simp [e]
  unfold fourier
  rw [sum_comm]
  simp only [h,sum_const_zero]

lemma Fsquare (hρ : ρ ≠ 1) :
    ∑ z, fourier (g ρ) z * fourier (g ρ) z = -(dim K:ℂ) := by
  rw [fourier_dot,g_dot hρ,mul_neg_one]

end Spread.NT
