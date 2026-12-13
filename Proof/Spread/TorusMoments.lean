module

public import Spread.TorusRow
public import Spread.TorusAuto
public import Spread.Packet

/-! All rows of a nonsplit torus eigenstate have identical second,
third and fourth moments. The third moment is a multiplicative transform
of a signed point count on the nonsplit torus. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Tor

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Twist K] [Canonical K]
variable {ρ : TC K} {v : Vec K}

def tLayer (m : Tor K) (u : K) :=
  ∑ v, ∑ w, if pt u * pt v * pt w=m then c (face u v w) else 0
def tSurface (m : Tor K) := ∑ u, tLayer m u
def tmellin (ρ : TC K) := ∑ m, ρ m * (tSurface m:ℂ)

lemma tcharacter_sum (ρ : TC K) :
    (∑ u, ∑ v, ∑ w, (c (face u v w):ℂ)*amp (tg ρ) u v w) = tmellin ρ := by
  let f (m : Tor K) (u v w : K) : ℂ := ρ m *
    (if pt u * pt v * pt w=m then (c (face u v w):ℂ) else 0)
  have e : tmellin ρ = ∑ m, ∑ u, ∑ v, ∑ w, f m u v w := by
    simp only [tmellin,tSurface,tLayer,Complex.ofReal_sum,mul_sum,f,apply_ite Complex.ofReal,
      Complex.ofReal_zero]
  rw [e,pass univ f]
  simp only [f,mul_ite,mul_zero,Fintype.sum_ite_eq,map_mul,amp,tg]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma tblocks (hρ : ρ ≠ 1) :
    blocks (tg ρ) = (dim K:ℂ)*(3*(dim K:ℂ)-1+tmellin ρ) := by
  rw [blocks_formula (tg ρ) (tg_cross ρ) (tg_sum hρ),tcharacter_sum]

lemma ts2 (hρ : ρ ≠ 1) (h : spectral ρ = Density.projector v) (b : Rows K) :
    s2 (r v b) = N K/M K := by
  have e : (∑ z ∈ nz K, Complex.normSq (fourier (tg ρ) z)) = dim K^2-1 := by
    have hh := parseval (tg ρ)
    rw [tg_energy,split_zero,tFzero hρ] at hh
    norm_num at hh
    linarith
  rw [s2,sum_congr rfl (fun x hx => torus_square h b (mem_nz.mp hx)),←sum_div,
    sq_nz (fun x => Complex.normSq (fourier (tg ρ) (x*slope b)))]
  simp_rw [mul_comm _ (slope b)]
  rw [scale_nz (slope_ne b) (fun x => Complex.normSq (fourier (tg ρ) x)),e]
  field_simp [M_ne K]
  unfold N M;ring

lemma ts4 (hρ : ρ ≠ 1) (h : spectral ρ = Density.projector v) (b : Rows K) :
    s4 (r v b) = (dim K*(2*dim K^2-3)-1)/M K^4 := by
  have e : (∑ z ∈ nz K, Complex.normSq (fourier (tg ρ) z)^2) = dim K*(2*dim K^2-3)-1 := by
    have hh := tfourth_exact hρ
    rw [split_zero,tFzero hρ] at hh
    norm_num at hh
    linarith
  have p (x : K) (hx : x ∈ nz K) :
      r v b x ^ 4 = Complex.normSq (fourier (tg ρ) (slope b * x^2))^2 / M K ^ 4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,torus_square h _ (mem_nz.mp hx),
      div_pow,←pow_mul,mul_comm (slope b)]
  rw [s4,sum_congr rfl p,←sum_div,
    sq_nz (fun x => Complex.normSq (fourier (tg ρ) (slope b*x))^2),
    scale_nz (slope_ne b) (fun x => Complex.normSq (fourier (tg ρ) x)^2),e]

lemma torus_triple (h : spectral ρ = Density.projector v) (b : Rows K)
    {x t : K} (hx : x ∈ nz K) (ht : t ∈ good K) :
    ((↑(r v b x*r v b (x*t)*r v b (x*(1+t))) : ℂ)) =
      -block3 (tg ρ) t (x^2*slope b)/(M K:ℂ)^3 := by
  have x0 := mem_nz.mp hx
  have t0 := (mem_good.mp ht).1
  have t1 : 1+t ≠ 0 := by rw [add_comm];exact (mem_good.mp (plus_good ht)).1
  rw [Complex.ofReal_mul,Complex.ofReal_mul,torus_r h b x0,
    torus_r h b (mul_ne_zero x0 t0),torus_r h b (mul_ne_zero x0 t1),
    show (x*t)^2*slope b=x^2*slope b*t^2 by ring,
    show (x*(1+t))^2*slope b=x^2*slope b*(1+t)^2 by ring,block3,←omega_triple]
  ring

lemma ts3 (hρ : ρ ≠ 1) (h : spectral ρ = Density.projector v) (b : Rows K) :
    (s3 (r v b):ℂ) =
      -((dim K:ℂ)*(3*(dim K:ℂ)-1+tmellin ρ)+((N K:ℂ)-1))/(M K:ℂ)^3 := by
  have p (t : K) (ht : t ∈ good K) :
      (∑ x ∈ nz K, (↑(r v b x*r v b (x*t)*r v b (x*(1+t))) : ℂ)) =
        -((∑ z, block3 (tg ρ) t z)+1)/(M K:ℂ)^3 := by
    rw [sum_congr rfl (fun _ hx => torus_triple h b hx ht),←sum_div,sum_neg_distrib,
      sq_nz (fun x => block3 (tg ρ) t (x*slope b)),split_zero]
    simp_rw [mul_comm _ (slope b)]
    rw [scale_nz (slope_ne b) (block3 (tg ρ) t)]
    have w : block3 (tg ρ) t 0 = -1 := by simp [block3,tFzero hρ]
    rw [w];ring
  simp only [s3,Complex.ofReal_sum]
  rw [sum_comm,sum_congr rfl p,←sum_div,sum_neg_distrib,sum_add_distrib,good_constC,←tblocks hρ]
  rw [mul_one];rfl

omit [System K] [Field K] [DecidableEq K] [Twist K] [Canonical K] in
lemma sum_rows (a : ℝ) : (∑ _ : Rows K, a) = M K * a := by
  simp [Rows,M,dim]

set_option maxHeartbeats 1200000 in
theorem torus_formula (hρ : ρ ≠ 1) (h : spectral ρ = Density.projector v) (hv : UnitState v) :
    (↑(2*T v):ℂ) =
      -(dim K:ℂ)*((dim K:ℂ)^2+1+tmellin ρ)/(M K:ℂ)^2 := by
  rw [terms hv]
  simp only [ts2 hρ h,ts4 hρ h,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_sum,ts3 hρ h,sum_const,card_univ,nsmul_eq_mul]
  have e : (Fintype.card (Rows K):ℂ) = (M K:ℂ) := by simp [Rows,M,dim]
  push_cast
  simp only [e]
  field_simp [M_neC K]
  unfold N M
  push_cast
  ring

end Spread.NT
