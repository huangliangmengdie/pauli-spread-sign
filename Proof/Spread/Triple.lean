module

public import Spread.CharacterState

/-! The phase of a Pauli triple and the rescaling of finite slopes. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]
variable (ρ : MC K)

omit [Fintype K] [DecidableEq K] in
lemma phase_three (s x t : K) :
    q s x * q s (x*t) * q s (x*(1+t)) = (c ((1+t+t^2)*(x^2*s)):ℂ) := by
  rw [show x*(1+t)=x+x*t by ring,q_add,
    show q s x * q s (x*t) * (q s x*q s (x*t)*c (s*x*(x*t))) =
      q s x ^ 2 * q s (x*t)^2 * c (s*x*(x*t)) by ring,
    q_sq,q_sq,←Complex.ofReal_mul,←Complex.ofReal_mul,←c_add,←c_add]
  congr 2
  ring

def packet (t z : K) :=
  (c ((1+t+t^2)*z):ℂ) * fourier (g ρ) z *
    fourier (g ρ) (z*t^2) * fourier (g ρ) (z*(1+t)^2)

lemma r_triple (s : K) {x t : K} (hx : x ∈ nz K) (ht : t ∈ good K) :
    ((↑(r (psi ρ) (some s) x*r (psi ρ) (some s) (x*t)*
      r (psi ρ) (some s) (x*(1+t))) : ℂ)) = packet ρ t (x^2*s)/(N K:ℂ)^3 := by
  have x0 := mem_nz.mp hx
  have t0 := (mem_good.mp ht).1
  have t1 : 1+t ≠ 0 := by rw [add_comm];exact (mem_good.mp (plus_good ht)).1
  rw [Complex.ofReal_mul,Complex.ofReal_mul,slope_r _ _ x0,
    slope_r _ _ (mul_ne_zero x0 t0),slope_r _ _ (mul_ne_zero x0 t1),
    show s*(x*t)^2=x^2*s*t^2 by ring,show s*(x*(1+t))^2=x^2*s*(1+t)^2 by ring,
    mul_comm s (x^2),packet,←phase_three]
  ring

def packets := ∑ t ∈ good K, ∑ z, packet ρ t z

lemma s3_finite :
    ((↑(∑ s : K, s3 (r (psi ρ) (some s))):ℂ)) = packets ρ/(N K:ℂ)^2 := by
  simp only [Complex.ofReal_sum,s3]
  have e (x : K) (hx : x ∈ nz K) :
      (∑ s, ∑ t ∈ good K, ((↑(r (psi ρ) (some s) x*r (psi ρ) (some s) (x*t)*
        r (psi ρ) (some s) (x*(1+t))) : ℂ))) = packets ρ / (N K:ℂ)^3 := by
    rw [sum_comm,packets,sum_div]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_congr rfl (fun s _ => r_triple ρ s hx ht),←sum_div,
      scale (pow_ne_zero 2 (mem_nz.mp hx)) (packet ρ t)]
  rw [sum_comm,sum_congr rfl e,nz_constC]
  field_simp [N_neC K]

theorem s3_all :
    ((↑(∑ b, s3 (r (psi ρ) b)):ℂ)) =
      (packets ρ-((N K:ℂ)-1))/(N K:ℂ)^2 := by
  rw [Fintype.sum_option,vertical_s3,Complex.ofReal_add,s3_finite]
  push_cast
  ring

end Spread.NT
