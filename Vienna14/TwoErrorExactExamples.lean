module
public import Vienna14.TwoErrorBlockSpan
public import Vienna14.CompressionGuarantee

@[expose] public section
namespace Vienna14

def cyclicTwoErrorBlock (n : ℕ) (i : Fin n) : Fin 5 :=
  ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩

/-- An exact worst-case value: a universal lower bound, and a genuinely
independent e-element error family attaining the corresponding upper bound. -/
def ExactGuaranteedCode (n e k : ℕ) : Prop :=
  (∀ A : Fin e → Square n, ∃ X : Frame n k, Isometry X ∧
    Corrects X (Submodule.span ℂ (Set.range A))) ∧
  ∃ A : Fin e → Square n, LinearIndependent ℂ A ∧ ∀ (j : ℕ) (X : Frame n j),
    Isometry X → Corrects X (Submodule.span ℂ (Set.range A)) → j ≤ k

theorem contribution_twoErrorBlocks {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    (hcompress : let h := 5*k-n; let b := min h k; b*(2*h-b) ≤ 4)
    (hcard : ∀ b : Fin 5, Fintype.card {i : Fin n // cyclicTwoErrorBlock n i = b} ≤ k) :
    ExactGuaranteedCode n 2 k := by
  constructor
  · intro A
    exact guaranteed_knill_laflamme_code hk hkn A hcompress
  · let g := cyclicTwoErrorBlock n
    refine ⟨twoErrorA g, twoErrorA_linearIndependent g ?_ ?_,?_⟩
    · exact ⟨⟨1, by omega⟩,rfl⟩
    · exact ⟨⟨2, by omega⟩,rfl⟩
    · intro j X hX hCX
      refine block_upper_rank (twoErrorProj g) (twoErrorProj_sum g) (twoError_proj_mem g) ?_ hX hCX
      intro b
      rw [twoErrorProj_rank]
      exact hcard b

/-- Manuscript value c(2,13)=3, including an explicit matching upper witness. -/
theorem exactGuaranteedCode_2_13 : ExactGuaranteedCode 13 2 3 := by
  apply contribution_twoErrorBlocks <;> decide +kernel

/-- Manuscript value c(2,18)=4, including an explicit matching upper witness. -/
theorem exactGuaranteedCode_2_18 : ExactGuaranteedCode 18 2 4 := by
  apply contribution_twoErrorBlocks <;> decide +kernel

#print axioms exactGuaranteedCode_2_13
#print axioms exactGuaranteedCode_2_18
end Vienna14
