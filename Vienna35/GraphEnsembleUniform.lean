module
public import Vienna35.GraphCharacterCut
public import Mathlib.Data.Matrix.Mul

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
open Matrix

/-- A finite weighted graph ensemble is diagonal on a given cut when the
weighted label character cancels along each nonzero graph-cut null vector.
The exact diagonal is fixed by the normalization factor, independently of
the label distribution. -/
theorem graphEnsemble_uniform_of_kernelCancellation
    {F A B J : Type*} [Field F] [Fintype F] [Fintype A] [Fintype B] [Fintype J]
    (P : FieldPhase F) (c : ℂ) (qa : (A → F) → F) (qb : (B → F) → F)
    (M : Matrix B A F) (labelA : J → A → F) (labelB : J → B → F)
    (w : J → ℂ) (hw : ∑ j, w j = 1)
    (hvanish : ∀ d : A → F, d ≠ 0 → M *ᵥ d = 0 →
      (∑ j, w j * P.χ (dotProduct (labelA j) d)) = 0) (a a' : A → F) :
    let V j := splitGraphVector P c (fun x => qa x + dotProduct (labelA j) x) qb
      (fun x => M *ᵥ x) (labelB j)
    (∑ j, w j * crossReduction (V j) (V j) a a') =
      if a = a' then c * star c * (Fintype.card (B → F) : ℂ) else 0 := by
  dsimp only
  by_cases he : a = a'
  · subst a'
    simp only [splitGraph_crossReduction, sub_self, add_zero,
      show (fun _ : B => (0:F)) = 0 from rfl, ite_true, P.zero, mul_one]
    rw [← Finset.sum_mul, hw, one_mul]
  · simp only [he,ite_false]
    have hcoeff (j : J) :
        (fun i => (M *ᵥ a) i - (M *ᵥ a') i + (labelB j i - labelB j i)) = M *ᵥ (a-a') := by
      rw [Matrix.mulVec_sub]
      funext i
      simp
    simp_rw [splitGraph_crossReduction, hcoeff]
    by_cases hM : M *ᵥ (a-a') = 0
    · simp only [hM,ite_true]
      have hf (j : J) : qa a + dotProduct (labelA j) a - (qa a' + dotProduct (labelA j) a') =
          (qa a - qa a') + dotProduct (labelA j) (a-a') := by
        rw [dotProduct_sub]
        ring
      simp_rw [hf,P.add]
      calc
        _ = (c * star c * P.χ (qa a - qa a') * (Fintype.card (B → F) : ℂ)) *
            ∑ j, w j * P.χ (dotProduct (labelA j) (a-a')) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = 0 := by rw [hvanish _ (sub_ne_zero.mpr he) hM, mul_zero]
    · simp [hM]

#print axioms Vienna35.graphEnsemble_uniform_of_kernelCancellation
end
end Vienna35
