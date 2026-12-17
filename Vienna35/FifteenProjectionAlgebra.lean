module
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped Matrix
open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

def plusProjection (P : Matrix X X ℂ) := (1/2 : ℂ) • (1 + P)

def minusProjection (P : Matrix X X ℂ) := (1/2 : ℂ) • (1 - P)

theorem plusProjection_idem (P : Matrix X X ℂ) (hP : P*P = 1) :
    plusProjection P * plusProjection P = plusProjection P := by
  unfold plusProjection
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
    one_mul, one_mul, mul_one, hP]
  module

theorem minusProjection_eq_plus_neg (P : Matrix X X ℂ) :
    minusProjection P = plusProjection (-P) := by simp [minusProjection,plusProjection,sub_eq_add_neg]

theorem minusProjection_idem (P : Matrix X X ℂ) (hP : P*P = 1) :
    minusProjection P * minusProjection P = minusProjection P := by
  rw [minusProjection_eq_plus_neg]
  apply plusProjection_idem
  simp [hP]

theorem plusProjection_hermitian (P : Matrix X X ℂ) (hP : P.IsHermitian) :
    (plusProjection P).IsHermitian := by
  simp [plusProjection, Matrix.IsHermitian, Matrix.conjTranspose_smul, hP.eq]

theorem minusProjection_hermitian (P : Matrix X X ℂ) (hP : P.IsHermitian) :
    (minusProjection P).IsHermitian := by
  simp [minusProjection, Matrix.IsHermitian, Matrix.conjTranspose_smul, hP.eq]

theorem plusProjection_comm (Q P : Matrix X X ℂ) (h : Q*P = P*Q) :
    Q * plusProjection P = plusProjection P * Q := by
  simp [plusProjection, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, h]

theorem minusProjection_comm (Q P : Matrix X X ℂ) (h : Q*P = P*Q) :
    Q * minusProjection P = minusProjection P * Q := by
  simp [minusProjection, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul,h]

theorem idem_mul_of_comm (Q R : Matrix X X ℂ) (hQ : Q*Q=Q) (hR : R*R=R)
    (h : Q*R=R*Q) : (Q*R)*(Q*R)=Q*R := by
  calc
    (Q*R)*(Q*R)= (Q*(R*Q))*R := by simp only [Matrix.mul_assoc]
    _ = (Q*Q)*(R*R) := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = Q*R := by rw [hQ,hR]

theorem hermitian_mul_of_comm (Q R : Matrix X X ℂ) (hQ : Q.IsHermitian)
    (hR : R.IsHermitian) (h : Q*R=R*Q) : (Q*R).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hQ.eq,hR.eq,←h]

theorem projection_splitting (Q P : Matrix X X ℂ) (hQP : Q*P=P*Q)
    (hQ : Q*Q=Q) (hP : P*P=1) (hQH : Q.IsHermitian) (hPH : P.IsHermitian) :
    let Rp := Q * plusProjection P
    let Rm := Q * minusProjection P
    Rp*Rp=Rp ∧ Rm*Rm=Rm ∧ Rp.IsHermitian ∧ Rm.IsHermitian ∧ Rp+Rm=Q := by
  refine ⟨idem_mul_of_comm _ _ hQ (plusProjection_idem _ hP) (plusProjection_comm _ _ hQP),
    idem_mul_of_comm _ _ hQ (minusProjection_idem _ hP) (minusProjection_comm _ _ hQP),
    hermitian_mul_of_comm _ _ hQH (plusProjection_hermitian _ hPH) (plusProjection_comm _ _ hQP),
    hermitian_mul_of_comm _ _ hQH (minusProjection_hermitian _ hPH) (minusProjection_comm _ _ hQP),?_⟩
  rw [← mul_add, plusProjection, minusProjection, ← smul_add]
  have he : (1 + P) + (1 - P) = (2 : ℂ) • (1 : Matrix X X ℂ) := by
    rw [sub_eq_add_neg]
    module
  rw [he, smul_smul, show (1/2 : ℂ) * 2 = 1 by norm_num, one_smul, mul_one]

theorem trace_eq_rank_of_idem (Q : Matrix X X ℂ) (hQ : Q*Q=Q) :
    Matrix.trace Q = (Q.rank : ℂ) := by
  have hh : IsIdempotentElem Q.toLin' := by
    change Q.toLin' ∘ₗ Q.toLin' = Q.toLin'
    rw [← Matrix.toLin'_mul, hQ]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hh).trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ X)] at ht
  change Matrix.trace (LinearMap.toMatrix' Q.toLin') = (Q.rank : ℂ) at ht
  simpa only [LinearMap.toMatrix'_toLin'] using ht

theorem projection_splitting_rank (Q P : Matrix X X ℂ) (hQP : Q*P=P*Q)
    (hQ : Q*Q=Q) (hP : P*P=1) (hQH : Q.IsHermitian) (hPH : P.IsHermitian)
    (hQtrace : Matrix.trace Q = 8) (hPQtrace : Matrix.trace (Q*P) = 0) :
    (Q*plusProjection P).rank = 4 ∧ (Q*minusProjection P).rank = 4 := by
  obtain ⟨hp,hm,_,_,_⟩ := projection_splitting Q P hQP hQ hP hQH hPH
  have he := trace_eq_rank_of_idem _ hp
  have hf := trace_eq_rank_of_idem _ hm
  rw [plusProjection,Matrix.mul_smul,mul_add,mul_one,Matrix.trace_smul,Matrix.trace_add,
    hQtrace,hPQtrace] at he
  rw [minusProjection,Matrix.mul_smul,mul_sub,mul_one,Matrix.trace_smul,Matrix.trace_sub,
    hQtrace,hPQtrace] at hf
  norm_num at he hf
  constructor
  · unfold plusProjection
    rw [Matrix.mul_smul,mul_add,mul_one,smul_add]
    exact_mod_cast he.symm
  · unfold minusProjection
    rw [Matrix.mul_smul,mul_sub,mul_one]
    exact_mod_cast hf.symm

#print axioms Vienna35.Fifteen.projection_splitting_rank
#print axioms Vienna35.Fifteen.projection_splitting
end
end Vienna35.Fifteen
