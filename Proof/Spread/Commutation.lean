module

public import Spread.MUB

/-! The symplectic commutation sign and two elementary consequences
of the Pauli frame. Each identity operator is counted once per row. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
open scoped ComplexConjugate
variable {K : Type} [Field K] [System K]

def commSign (a : Rows K) (x : K) (b : Rows K) (y : K) :=
  c (freq a x * disp b y + freq b y * disp a x)

lemma comm_symm (a b : Rows K) (x y : K) : commSign a x b y = commSign b y a x := by
  unfold commSign;rw [add_comm]

@[simp] lemma comm_square (a b : Rows K) (x y : K) : commSign a x b y ^ 2 = 1 := c_sq _
@[simp] lemma comm_same (a : Rows K) (x y : K) : commSign a x a y = 1 := by
  cases a with
  | none => simp [commSign,disp]
  | some t => simp [commSign,disp,freq,show t*y*x=t*x*y by ring]
@[simp] lemma comm_zero (a b : Rows K) (x : K) : commSign a x b 0 = 1 := by
  cases b <;> simp [commSign,disp,freq]

theorem op_commute (a : Rows K) (x : K) (b : Rows K) (y : K) (v : Vec K) (i : K) :
    op a x (op b y v) i = commSign a x b y * op b y (op a x v) i := by
  simp only [op,mul_add,c_add,Complex.ofReal_mul]
  rw [show i+disp a x+disp b y = i+disp b y+disp a x by ac_rfl]
  have h : (commSign a x b y:ℂ) * c (freq a x * disp b y) =
      c (freq b y * disp a x) := by
    rw [←Complex.ofReal_mul,commSign,c_add,mul_right_comm,c_mul,one_mul]
  conv_lhs => rw [←h]
  ring

variable [Fintype K]

lemma op_weight (v : Vec K) (a : Rows K) (x : K) : weight (op a x v) = weight v := by
  apply Complex.ofReal_injective
  rw [←self_pair,←self_pair,op_unitary]

lemma op_conj_r (v : Vec K) (a : Rows K) (x : K) (b : Rows K) (y : K) :
    r (op a x v) b y = commSign a x b y * r v b y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,←expect,←expect,←op_unitary v (op b y v) a x]
  simp only [pair,op_commute b y a x,comm_symm b a,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma comm_re (v : Vec K) (a : Rows K) (x : K) (b : Rows K) (y : K) :
    commSign a x b y * (pair (op a x v) (op b y v)).re =
    (pair (op a x v) (op b y v)).re := by
  have h : (commSign a x b y:ℂ) * pair (op a x v) (op b y v) =
      conj (pair (op a x v) (op b y v)) := by
    rw [pair_flip,hermitian,hermitian]
    simp only [pair,op_commute b y a x,comm_symm b a,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simpa only [Complex.re_ofReal_mul,Complex.conj_re] using congrArg Complex.re h

variable [DecidableEq K]

theorem pauli_overlap {v w : Vec K} (hv : UnitState v) (hw : UnitState w) :
    ∑ b, ∑ y, r v b y * r w b y =
    dim K * (1 + Complex.normSq (pair v w)) := by
  have h := pauli_frame v v w w
  unfold UnitState at hv hw
  rw [frameSum,←pair_flip v w,←mul_assoc,mul_assoc _ (pair v w),Complex.mul_conj] at h
  simp only [op_zero,self_pair,hv,hw,expect,Complex.ofReal_one,mul_one,
    ←Complex.ofReal_mul,←Complex.ofReal_sum,←Complex.ofReal_sub] at h
  have h' := Complex.ofReal_injective h
  linarith

lemma pauli_square {v : Vec K} (hv : UnitState v) :
    ∑ b, ∑ y, r v b y ^ 2 = 2 * dim K := by
  have h := pauli_overlap hv hv
  rw [self_pair,Complex.normSq_ofReal,show weight v=1 from hv,one_mul] at h
  simp only [←sq] at h
  linarith

lemma signed_square {v : Vec K} (hv : UnitState v) (a : Rows K) (x : K) :
    ∑ b, ∑ y, commSign a x b y * r v b y ^ 2 = dim K * (1 + r v a x ^ 2) := by
  have hw : UnitState (op a x v) := (op_weight v a x).trans hv
  have h := pauli_overlap hw hv
  rw [hermitian,expect,Complex.normSq_ofReal] at h
  simp only [op_conj_r,mul_assoc,←sq] at h
  exact h

lemma frame_action {v : Vec K} (hv : UnitState v) (u : Vec K) :
    ∑ b, ∑ y, (pair u (op b y v)).re * r v b y =
      2 * dim K * (pair u v).re := by
  have h := pauli_frame u v v v
  rw [frameSum] at h
  simp only [op_zero,self_pair,show weight v = 1 from hv,Complex.ofReal_one,mul_one,expect] at h
  have g := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,sub_zero] at g
  linarith

end Spread
