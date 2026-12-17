module
public import Vienna35.RootSeparation
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
namespace Vienna35
open scoped BigOperators
open Polynomial

variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]

/-- The determinant polynomial for a square matrix whose coefficient of the
perturbation variable is a constant multiple of the diagonal identity.
The entries of B can themselves be polynomials in the value parameter. -/
noncomputable def perturbationDet (q : R) (B : Matrix J J R) : R[X] :=
  ((X : R[X]) • (q • (1 : Matrix J J R)).map C + B.map C).det

theorem perturbationDet_top_coeff (q : R) (B : Matrix J J R) :
    (perturbationDet q B).coeff (Fintype.card J) = q ^ Fintype.card J := by
  rw [perturbationDet, coeff_det_X_add_C_card, Matrix.det_smul, Matrix.det_one, mul_one]

theorem perturbationDet_ne_zero [IsDomain R] (q : R) (hq : q ≠ 0) (B : Matrix J J R) :
    perturbationDet q B ≠ 0 := by
  intro h
  have hh := perturbationDet_top_coeff q B
  rw [h, coeff_zero] at hh
  exact (pow_ne_zero _ hq) hh.symm

/-- Evaluating both parameters of the determinant yields zero whenever the
evaluated row equations give a nonzero kernel vector. -/
theorem eval_perturbationDet_eq_zero (q : R) (B : Matrix J J R)
    (φ : R →+* ℝ) (t : ℝ) (w : J → ℝ) (hw : w ≠ 0)
    (hker : (t • (φ q • (1 : Matrix J J ℝ)) + B.map φ).mulVec w = 0) :
    (perturbationDet q B).eval₂ φ t = 0 := by
  change (eval₂RingHom φ t) (perturbationDet q B) = 0
  rw [perturbationDet, RingHom.map_det]
  have hm :
      (((X : R[X]) • (q • (1 : Matrix J J R)).map C + B.map C).map (eval₂RingHom φ t)) =
        t • (φ q • (1 : Matrix J J ℝ)) + B.map φ := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
      smul_eq_mul, apply_ite] <;> ring
  change (((X : R[X]) • (q • (1 : Matrix J J R)).map C + B.map C).map (eval₂RingHom φ t)).det = 0
  rw [hm]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hker⟩

/-- Any degree 2N+1 monomial in N variables contains a cube multiplier. -/
theorem exists_cube_in_degree (α : J → ℕ) (hα : ∑ i, α i = 2 * Fintype.card J + 1) :
    ∃ i, 3 ≤ α i := by
  by_contra! hn
  have hsum : (∑ i, α i) ≤ ∑ _ : J, 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.le_of_lt_succ (hn i)
  rw [Finset.sum_const, Finset.card_univ] at hsum
  change (∑ i, α i) ≤ (Fintype.card J) * 2 at hsum
  rw [hα] at hsum
  omega

#print axioms Vienna35.perturbationDet_ne_zero
#print axioms Vienna35.eval_perturbationDet_eq_zero
end Vienna35
