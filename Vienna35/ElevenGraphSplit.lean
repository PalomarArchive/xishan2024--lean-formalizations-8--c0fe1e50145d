module
public import Vienna35.ElevenLocal
public import Vienna35.ElevenCutIndex
public import Vienna35.FiniteFieldPhase

@[expose] public section
namespace Vienna35.Eleven
noncomputable section
open scoped BigOperators Classical
open Matrix
set_option maxHeartbeats 1500000

theorem quaternaryG_symmetric : ∀ i j, quaternaryG i j = quaternaryG j i := by
  decide +kernel

def physicalCut (S : Finset (Fin 11)) (h : S.card = 5) : Fin 5 ⊕ Fin 6 ≃ Fin 11 :=
  (Equiv.sumCongr (indexCut S h) ((indexCut Sᶜ (by simp [Finset.card_compl,h])).trans (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))).trans
    (Equiv.sumCompl (p := fun i => i ∈ S))

theorem physicalCut_inl (S : Finset (Fin 11)) (h : S.card = 5) (i : Fin 5) :
    physicalCut S h (.inl i) = retained (cutList S) i :=
  indexCut_retained S h i

theorem physicalCut_inr (S : Finset (Fin 11)) (h : S.card = 5) (i : Fin 6) :
    physicalCut S h (.inr i) = traced (cutList S) i :=
  indexCut_traced S h i

/-- Direct decomposition of the manuscript's physical-order graph phase
into the two internal quadratic terms and the graph cut pairing. -/
theorem graphQuadratic_split (S : Finset (Fin 11)) (h : S.card = 5) (y : Fin 11 → F4) :
    graphQuadratic id y =
      graphQuadratic (retained (cutList S)) (y ∘ retained (cutList S)) +
      graphQuadratic (traced (cutList S)) (y ∘ traced (cutList S)) +
      dotProduct ((graphBlock (cutList S))ᵀ *ᵥ (y ∘ retained (cutList S)))
        (y ∘ traced (cutList S)) := by
  let W (i j : Fin 11) : F4 := quaternaryG i j * y i * y j
  let Q (i j : Fin 11) : F4 := if i < j then W i j else 0
  let A := retained (cutList S)
  let B := traced (cutList S)
  let e := physicalCut S h
  have hsum (f : Fin 11 → F4) : (∑ i, f i) = (∑ i : Fin 5, f (A i)) + ∑ j : Fin 6, f (B j) := by
    rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
    simp [e, A, B, physicalCut_inl, physicalCut_inr]
  have hsplit : (∑ i : Fin 11, ∑ j : Fin 11, Q i j) =
      (∑ i : Fin 5, ∑ j : Fin 5, Q (A i) (A j)) +
      (∑ i : Fin 6, ∑ j : Fin 6, Q (B i) (B j)) +
      (∑ j : Fin 6, ∑ i : Fin 5, (Q (A i) (B j) + Q (B j) (A i))) := by
    rw [hsum]
    simp_rw [hsum (Q _), Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => Q (A i) (B j))]
    abel
  have hw (i : Fin 5) (j : Fin 6) : Q (A i) (B j) + Q (B j) (A i) = W (A i) (B j) := by
    have hne : A i ≠ B j := by
      dsimp [A,B]
      rw [← physicalCut_inl S h i, ← physicalCut_inr S h j]
      intro hh
      exact Sum.inl_ne_inr ((physicalCut S h).injective hh)
    have hsym : W (B j) (A i) = W (A i) (B j) := by
      simp [W, quaternaryG_symmetric (B j) (A i), mul_right_comm]
    rcases lt_or_gt_of_ne hne with hh | hh
    · simp [Q, hh, hh.not_gt]
    · simp [Q, hh, hh.not_gt, hsym]
  change (∑ i : Fin 11, ∑ j : Fin 11, Q i j) = _
  rw [hsplit]
  simp_rw [hw]
  have hA : (∑ i : Fin 5, ∑ j : Fin 5, Q (A i) (A j)) =
      graphQuadratic A (y ∘ A) := rfl
  have hB : (∑ i : Fin 6, ∑ j : Fin 6, Q (B i) (B j)) =
      graphQuadratic B (y ∘ B) := rfl
  have hAB : (∑ j : Fin 6, ∑ i : Fin 5, W (A i) (B j)) =
      dotProduct ((graphBlock (cutList S))ᵀ *ᵥ (y ∘ A)) (y ∘ B) := by
    simp only [graphBlock, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply,
      Function.comp_apply, Finset.sum_mul]
    rfl
  exact congrArg₂ (·+·) (congrArg₂ (·+·) hA hB) hAB

end
end Vienna35.Eleven
