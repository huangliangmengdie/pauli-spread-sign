module

public import Spread.Rule
public import Spread.Odd
public import Spread.TorusSurface

/-! Normalized scores of the split and nonsplit torus ensembles.
The average and the nonidentity Fourier coefficients are explicit. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Tor
open scoped ComplexConjugate

def meanS (q e : ℝ) := q*(3*q^3-19*q^2+28*q-2+2*e*(q-1))/(2*(q-1)^4)
def meanU (q : ℝ) := q^2*(q-2)/(2*(q+1)^3)
def offsetS (q e : ℝ) := -(2*q^2-13*q+1-2*e*(q-1))/(q-1)^2
def offsetU (q : ℝ) := -(2*q-1)/(q+1)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K]

omit [System K] [Canonical K] in
lemma orderS : orderR K = N K := by
  rw [orderR,Fintype.card_units,Nat.cast_sub Fintype.one_lt_card.le,Nat.cast_one];rfl

def splitW (ρ : MC K) : ℝ := if ρ=1 then 0 else T (psi ρ) / N K

omit [Canonical K] in
lemma splitSum (ρ : MC K) : spectralSum surface ρ = mellin ρ := by
  rw [spectralSum,split_zero,MulChar.map_zero,zero_mul,zero_add];rfl

lemma split_total :
    spectralSum (surface (K:=K)) 1 = ((dim K^2-6-2*c (1:K):ℝ):ℂ) := by
  rw [splitSum,mellin,←surface_total,Complex.ofReal_sum]
  exact sum_congr rfl fun _ hm => by
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_nz.mp hm)),one_mul]

lemma split_rule :
    Rule (splitW (K:=K)) surface (baseTerm K/(2*N K^4)) (dim K/(2*N K^3)) := by
  refine ⟨by simp [splitW],fun ρ hρ => ?_⟩
  have e := score_formula ρ hρ
  rw [score] at e
  rw [splitW,ite_eq_right hρ,splitSum]
  push_cast at *
  field_simp [N_neC K]
  linear_combination e

lemma split_mean : ∑ ρ : MC K, splitW ρ = meanS (dim K) (c (1:K)) := by
  rw [split_rule.total split_total,orderS,surface_one,baseTerm,meanS]
  have hn := N_ne K
  unfold N at *
  field_simp
  ring

omit [System K] [Canonical K] in
lemma phi_not_one {k : K} (hk : k ∈ good K) : 1 ≠ phi k := by
  rw [Ne,phi,eq_div_iff (mem_good.mp hk).1,one_mul]
  simp

lemma split_value {k : K} (hk : k ∈ good K) :
    synth splitW (phi k) =
      ((dim K/(2*N K^2)*(c (1:K)*X (k^2+k)+offsetS (dim K) (c (1:K))):ℝ):ℂ) := by
  rw [split_rule.inverse split_total (isUnit_iff_ne_zero.mpr (phi_ne hk)),
    ite_eq_right (phi_not_one hk),orderS,surface_X hk]
  congr 1
  rw [baseTerm,offsetS]
  have hn := N_ne K
  unfold N at *
  field_simp
  ring

variable [Twist K]

lemma orderU : orderR (Tor K) = M K := by
  rw [orderR,←Fintype.card_congr (toUnits (G:=Tor K)).toEquiv,tor_card]
  simp [dim,M]

def torusW (ρ : TC K) : ℝ := if ρ=1 then 0 else
  (-(dim K:ℂ)*((dim K:ℂ)^2+1+tmellin ρ)/(M K:ℂ)^2).re / (2*M K)

lemma torus_value {ρ : TC K} (hρ : ρ ≠ 1) {v : Vec K}
    (h : spectral ρ = Density.projector v) (hv : UnitState v) : torusW ρ = T v / M K := by
  rw [torusW,ite_eq_right hρ,←torus_formula hρ h hv,Complex.ofReal_re]
  ring

lemma nonsplit_total :
    spectralSum (tSurface (K:=K)) 1 = (↑(dim K^2):ℂ) := by
  rw [spectralSum,←tsurface_total (K:=K),Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => by rw [MulChar.one_apply (Group.isUnit _),one_mul]

lemma torus_rule :
    Rule (torusW (K:=K)) tSurface (-dim K*(dim K^2+1)/(2*M K^3)) (-dim K/(2*M K^3)) := by
  refine ⟨by simp [torusW],fun ρ hρ => ?_⟩
  obtain ⟨v,hv,h⟩ := spectral_pure hρ
  have e := torus_formula hρ h hv
  rw [torus_value hρ h hv,show spectralSum tSurface ρ=tmellin ρ from rfl]
  push_cast at *
  field_simp [M_neC K] at *
  linear_combination e

lemma torus_mean : ∑ ρ : TC K, torusW ρ = meanU (dim K) := by
  rw [torus_rule.total nonsplit_total,orderU,tsurface_one,meanU]
  have hn := M_ne K
  unfold M at *
  field_simp
  ring

lemma nonsplit_value (k : K) :
    synth torusW (pt k) =
      ((dim K/(2*M K^2)*(c (1:K)*X (Q k)+offsetU (dim K)):ℝ):ℂ) := by
  rw [torus_rule.inverse nonsplit_total (Group.isUnit (pt k)),ite_eq_right (Ne.symm (pt_ne k)),
    orderU,tsurface_X]
  congr 1
  rw [offsetU]
  have hn := M_ne K
  unfold M at *
  field_simp
  ring

end Spread.NT
