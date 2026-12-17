module
public import Vienna14.Span
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace Vienna14
open scoped BigOperators Matrix

noncomputable def productWithIdentitySpan {n : ℕ} (E : Submodule ℂ (Square n)) :
    Submodule ℂ (Square n) :=
  Submodule.span ℂ ({1} ∪ {H | ∃ A ∈ E, ∃ B ∈ E, H = Aᴴ * B})

theorem corrects_productWithIdentitySpan_scalar {n k : ℕ}
    {X : Frame n k} {E : Submodule ℂ (Square n)}
    (hX : Isometry X) (hc : Corrects X E) {H : Square n}
    (hH : H ∈ productWithIdentitySpan E) : IsScalar (Xᴴ * H * X) := by
  apply Submodule.span_induction (p := fun H _ => IsScalar (Xᴴ * H * X)) _ _ _ _ hH
  · rintro H (h | ⟨A,hA,B,hB,rfl⟩)
    · rw [Set.mem_singleton_iff] at h
      subst H
      rw [Matrix.mul_one,show Xᴴ * X = 1 from hX]
      exact ⟨1, (one_smul _ _).symm⟩
    · simpa only [compressedPair,Matrix.mul_assoc] using hc A hA B hB
  · simpa using IsScalar.zero k
  · intro H J _ _ hH hJ
    simpa only [Matrix.mul_add,Matrix.add_mul] using hH.add hJ
  · intro a H _ hH
    simpa only [Matrix.mul_smul,Matrix.smul_mul] using hH.smul a

/-- If the unit and error products span a resolution of identity into
small blocks, no correcting code can exceed the largest block. -/
theorem block_upper_rank {B : Type*} [Fintype B] {n k r : ℕ}
    {E : Submodule ℂ (Square n)} (P : B → Square n)
    (hunit : ∑ b, P b = 1) (hspan : ∀ b, P b ∈ productWithIdentitySpan E)
    (hr : ∀ b, (P b).rank ≤ r)
    {X : Frame n k} (hX : Isometry X) (hc : Corrects X E) :
    k ≤ r := by
  by_cases hk : k = 0
  · simp [hk]
  have hne : (1 : Square k) ≠ 0 := by
    letI : Nonempty (Fin k) := ⟨⟨0,Nat.pos_of_ne_zero hk⟩⟩
    exact one_ne_zero
  have hsome : ∃ b, Xᴴ * P b * X ≠ 0 := by
    by_contra! hh
    have h := congrArg (fun F : Square n => Xᴴ * F * X) hunit
    simp only [Matrix.mul_sum,Matrix.sum_mul,hh,Finset.sum_const_zero,
      Matrix.mul_one,show Xᴴ * X = 1 from hX] at h
    exact hne h.symm
  obtain ⟨b,hb⟩ := hsome
  obtain ⟨z,hz⟩ := corrects_productWithIdentitySpan_scalar hX hc (hspan b)
  have hzn : z ≠ 0 := fun h => hb (by simpa [h] using hz)
  have hdiag : z • (1 : Square k) = Matrix.diagonal (fun _ : Fin k => z) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply,Matrix.diagonal_apply,hij]
  have hfull : (Xᴴ * P b * X).rank = k := by
    rw [hz,hdiag,Matrix.rank_diagonal]
    simp [hzn]
  rw [← hfull]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (hr b))

#print axioms block_upper_rank
end Vienna14
