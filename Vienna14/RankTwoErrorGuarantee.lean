module
public import Vienna14.CommonRankTwoCompression
public import Vienna14.GeneralBlockGuarantee
@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix

theorem guaranteed_rank_two_code {n e : ℕ} (A : Fin e → Square n) (hn : e*e+2 ≤ n) :
    ∃ X : Frame n 2, Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range A)) := by
  let E : Fin e × Fin e ≃ Fin (e*e) := finProdFinEquiv
  let H (t : Fin (e*e)) := hermitianErrorCoordinates A (E.symm t).1 (E.symm t).2
  obtain ⟨X,hX,hS⟩ := common_rank_two_compression hn H
    (fun t => hermitianErrorCoordinates_hermitian A _ _)
  have hpair (i j : Fin e) : IsScalar (compress X (hermitianErrorCoordinates A i j)) := by
    simpa [H] using hS (E (i,j))
  refine ⟨X,hX,(corrects_iff_diagonal_and_offDiagonal_parts X A).mpr ⟨?_,?_⟩⟩
  · intro i
    simpa [hermitianErrorCoordinates] using hpair i i
  · intro i j hij
    refine ⟨?_,?_⟩
    · simpa [hermitianErrorCoordinates, hij, hij.ne] using hpair i j
    · simpa [hermitianErrorCoordinates, not_lt_of_ge hij.le, hij.ne.symm] using hpair j i

theorem manuscript_k_two_exact {n e : ℕ} (he : e < n)
    (h₂ : blockCeil n (e*e+1) = 2) : ExactGuaranteedCode n e 2 := by
  refine ⟨fun A => guaranteed_rank_two_code A ?_,?_⟩
  · have hs := blockCeil_previous_smaller (show 0 < n by omega) (show 0 < e*e+1 by omega)
    rw [h₂] at hs
    simp at hs
    omega
  · rw [← h₂]
    exact generalBlock_upper_witness he

#print axioms manuscript_k_two_exact
end Vienna14
