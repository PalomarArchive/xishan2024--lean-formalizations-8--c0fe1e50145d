module
public import Vienna35.ReplicaProjector
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical Matrix ComplexOrder MatrixOrder

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]

theorem replicaProjector_hermitian : (replicaProjector (X := X) (I := I)).IsHermitian := by
  ext x y
  have he (p : Equiv.Perm I) : x = y ∘ p ↔ y = x ∘ (p⁻¹ : Equiv.Perm I) := by
    constructor
    · intro h
      funext i
      have hh := congrFun h (p⁻¹ i)
      simpa [Function.comp_def] using hh.symm
    · intro h
      funext i
      have hh := congrFun h (p i)
      simpa [Function.comp_def] using hh.symm
  simp only [Matrix.conjTranspose_apply, replicaProjector, star_mul, star_inv₀,
    star_natCast, star_sum, apply_ite, star_one, star_zero, he]
  rw [mul_comm]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm I)) (fun p => if y = x ∘ p then (1 : ℂ) else 0)

theorem replicaProjector_idempotent :
    replicaProjector (X := X) (I := I) * replicaProjector = replicaProjector := by
  ext x y
  have hp (p : Equiv.Perm I) : replicaProjector (x ∘ p) y = replicaProjector x y :=
    replicaProjector_symmetric p 1 x y
  have hrow (u : I → X) :
      (replicaProjector (X := X) (I := I)).mulVec (fun z => replicaProjector z y) u =
        replicaProjector u y := by
    have hp' (p : Equiv.Perm I) : replicaProjector (u ∘ p) y = replicaProjector u y :=
      replicaProjector_symmetric p 1 u y
    simp only [Matrix.mulVec, dotProduct]
    conv_lhs =>
      enter [2, z, 1]
      rw [replicaProjector]
    simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hp', Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hc : (Fintype.card (Equiv.Perm I) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [inv_mul_cancel₀ hc, one_mul]
  exact hrow x


theorem outer_hermitian {Y : Type*} (w : Y → ℂ) : (outerMatrix w).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, outerMatrix, mul_comm]

theorem outer_idempotent {Y : Type*} [Fintype Y] (w : Y → ℂ)
    (hw : ∑ y, star (w y) * w y = 1) :
    outerMatrix w * outerMatrix w = outerMatrix w := by
  ext i j
  simp only [Matrix.mul_apply, outerMatrix]
  conv_lhs =>
    enter [2, y]
    rw [show w i * star (w y) * (w y * star (w j)) =
      w i * (star (w y) * w y) * star (w j) by ring]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hw, mul_one]

theorem mul_outer_fixed {Y : Type*} [Fintype Y] (P : Matrix Y Y ℂ) (w : Y → ℂ)
    (h : P.mulVec w = w) : P * outerMatrix w = outerMatrix w := by
  ext i j
  simp only [Matrix.mul_apply, outerMatrix, ← mul_assoc, ← Finset.sum_mul]
  rw [show (∑ x, P i x * w x) = w i from congrFun h i]

theorem projector_sub_outer_psd {Y : Type*} [Fintype Y] (P : Matrix Y Y ℂ)
    (hP : P.IsHermitian) (hPP : P * P = P) (w : Y → ℂ)
    (hfix : P.mulVec w = w) (hw : ∑ y, star (w y) * w y = 1) :
    (P - outerMatrix w).PosSemidef := by
  have hO := outer_hermitian w
  have hPO := mul_outer_fixed P w hfix
  have hOP : outerMatrix w * P = outerMatrix w := by
    have hh := congrArg Matrix.conjTranspose hPO
    simpa only [Matrix.conjTranspose_mul, hO.eq, hP.eq] using hh
  have hQ : (P - outerMatrix w).IsHermitian := hP.sub hO
  have hQQ : (P - outerMatrix w) * (P - outerMatrix w) = P - outerMatrix w := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, hPO, hOP, outer_idempotent w hw, sub_self, sub_zero]
  have hp := Matrix.posSemidef_conjTranspose_mul_self (P - outerMatrix w)
  rwa [hQ.eq, hQQ] at hp

theorem trace_mul_psd_re_nonneg {Y : Type*} [Fintype Y] (Q H : Matrix Y Y ℂ)
    (hQ : Q.PosSemidef) (hH : H.PosSemidef) : 0 ≤ (Q * H).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.star_eq_conjTranspose]
  have hp := hQ.conjTranspose_mul_mul_same Bᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hp
  simpa [← Matrix.mul_assoc] using (Complex.nonneg_iff.mp hp.trace_nonneg).1

theorem trace_dominates_fixed_expectation {Y : Type*} [Fintype Y] (P H : Matrix Y Y ℂ)
    (hP : P.IsHermitian) (hPP : P * P = P) (hH : H.PosSemidef) (w : Y → ℂ)
    (hfix : P.mulVec w = w) (hw : ∑ y, star (w y) * w y = 1) :
    (matrixExpectation H w).re ≤ (P * H).trace.re := by
  have ht := trace_mul_psd_re_nonneg _ H (projector_sub_outer_psd P hP hPP w hfix hw) hH
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm (outerMatrix w),
    trace_mul_outer] at ht
  linarith

#print axioms Vienna35.trace_dominates_fixed_expectation
end
end Vienna35
