module
public import Vienna35.FifteenProjectionAlgebra
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open Matrix
open scoped Matrix BigOperators

theorem projection_eigenvalues_zero_or_one {X : Type*} [Fintype X] [DecidableEq X]
    {A : Matrix X X ℂ} (hH : A.IsHermitian) (hI : A*A=A) (i : X) :
    hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
  let U := star hH.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ _ U
  let d : X → ℂ := fun j => (hH.eigenvalues j : ℂ)
  have hD : C A = diagonal d := hH.conjStarAlgAut_star_eigenvectorUnitary
  have hDD : diagonal d * diagonal d = diagonal d := by
    rw [← hD, ← map_mul, hI]
  have he := congrArg (fun M : Matrix X X ℂ => M i i) hDD
  simp only [diagonal_mul_diagonal,diagonal_apply_eq] at he
  change (hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) = (hH.eigenvalues i : ℂ) at he
  have he' : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast he
  exact mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by linarith [he']) |>.imp id
    (fun h => sub_eq_zero.mp h)

/-- A genuine Hermitian idempotent has a pure-state expansion with exactly
its rank many orthonormal columns. -/
theorem projection_outerProducts {X : Type*} [Fintype X] [DecidableEq X]
    {A : Matrix X X ℂ} {r : Nat} (hH : A.IsHermitian) (hI : A*A=A) (hr : A.rank = r) :
    ∃ u : Fin r → X → ℂ, ∀ x y, A x y = ∑ i, u i x * star (u i y) := by
  classical
  let U : Matrix X X ℂ := hH.eigenvectorUnitary
  let S := {j : X // hH.eigenvalues j ≠ 0}
  have hc : Fintype.card S = r := hH.rank_eq_card_non_zero_eigs.symm.trans hr
  let e : S ≃ Fin r := Fintype.equivFinOfCardEq hc
  let u (i : Fin r) := fun x => U x (e.symm i)
  refine ⟨u,fun x y => ?_⟩
  have hA : A = U * diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ := by
    nth_rw 1 [hH.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply,Matrix.mul_assoc,Matrix.star_eq_conjTranspose,U,Function.comp_def]
  rw [hA, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j => hH.eigenvalues j ≠ 0)]
  have hz : (∑ j ∈ Finset.univ.filter (fun j => ¬hH.eigenvalues j ≠ 0),
        U x j * (hH.eigenvalues j : ℂ) * star (U y j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have he : hH.eigenvalues j = 0 := by simpa using (Finset.mem_filter.mp hj).2
    simp [he]
  rw [hz,add_zero]
  rw [← Equiv.sum_comp e (fun i => u i x * star (u i y))]
  rw [Finset.sum_subtype (Finset.univ.filter (fun j => hH.eigenvalues j ≠ 0))
    (fun j => by change j ∈ _ ↔ hH.eigenvalues j ≠ 0; simp) (fun j => U x j * (hH.eigenvalues j : ℂ) * star (U y j))] 
  apply Finset.sum_congr rfl
  intro j _
  have hj := (projection_eigenvalues_zero_or_one hH hI j.val).resolve_left j.property
  simp [hj,u]

#print axioms Vienna35.Fifteen.projection_outerProducts
end
end Vienna35.Fifteen
