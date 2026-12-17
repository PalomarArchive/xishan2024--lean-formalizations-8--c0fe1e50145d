module
public import Vienna14.BlockLabelDiagonal

@[expose] public section
namespace Vienna14
open scoped BigOperators Matrix
open Matrix

noncomputable def generalBlockA {n e : ℕ} (g : Fin n → BlockLabel e) (a : Fin e) : Square n :=
  diagonal (fun i => blockLabelValue (g i) a)

noncomputable def generalBlockProj {n e : ℕ} (g : Fin n → BlockLabel e) (b : BlockLabel e) : Square n :=
  diagonal (fun i => blockLabelIndicator (g i) b)

noncomputable def generalBlockProduct {n e : ℕ} (g : Fin n → BlockLabel e) (a b : Fin e) : Square n :=
  (generalBlockA g a)ᴴ * generalBlockA g b

theorem generalBlockProduct_diag {n e : ℕ} (g : Fin n → BlockLabel e) (a b : Fin e) :
    generalBlockProduct g a b =
      diagonal (fun i => star (blockLabelValue (g i) a) * blockLabelValue (g i) b) := by
  simp [generalBlockProduct,generalBlockA,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]

theorem generalBlockProj_sum {n e : ℕ} (g : Fin n → BlockLabel e) :
    ∑ b, generalBlockProj g b = 1 := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [generalBlockProj,blockLabelIndicator,Matrix.sum_apply,Finset.sum_ite_eq]
  · simp [generalBlockProj,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply,hij]

theorem generalBlockProj_rank {n e : ℕ} (g : Fin n → BlockLabel e) (b : BlockLabel e) :
    (generalBlockProj g b).rank = Fintype.card {i // g i = b} := by
  classical
  rw [generalBlockProj, Matrix.rank_diagonal]
  let h : {i : Fin n // blockLabelIndicator (g i) b ≠ 0} ≃ {i // g i = b} :=
    { toFun := fun i => ⟨i.1,by simpa [blockLabelIndicator] using i.2⟩
      invFun := fun i => ⟨i.1,by simp [blockLabelIndicator,i.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr h

theorem generalBlockA_linearIndependent {n e : ℕ} (g : Fin n → BlockLabel e)
    (hg : ∀ a : Fin e, ∃ i, g i = some (.inl a)) :
    LinearIndependent ℂ (generalBlockA g) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro v hv a
  obtain ⟨i,hi⟩ := hg a
  have h := congrArg (fun M : Square n => M i i) hv
  simpa [generalBlockA,Matrix.sum_apply,Matrix.smul_apply,blockLabelValue,hi,
    smul_eq_mul,Finset.sum_ite_eq,eq_comm] using h

theorem generalBlockPairProj_eq {n e : ℕ} (g : Fin n → BlockLabel e) (p : BlockPair e) (u : Bool) :
    generalBlockProj g (some (.inr (p,u))) =
      if u then (-(1/2 : ℂ) * Complex.I) •
        (generalBlockProduct g p.1.1 p.1.2 - generalBlockProduct g p.1.2 p.1.1)
      else (1/2 : ℂ) •
        (generalBlockProduct g p.1.1 p.1.2 + generalBlockProduct g p.1.2 p.1.1) := by
  ext i j
  by_cases he : i = j
  · subst j
    cases u
    · simp only [Bool.false_eq_true,ite_false,generalBlockProj,generalBlockProduct_diag,
        Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_apply_eq,smul_eq_mul]
      rw [blockLabel_cross_value,blockLabel_reverse_cross_value]
      exact (blockLabel_extract_real_pair p (g i)).symm
    · simp only [ite_true,generalBlockProj,generalBlockProduct_diag,
        Matrix.smul_apply,Matrix.sub_apply,Matrix.diagonal_apply_eq,smul_eq_mul]
      rw [blockLabel_cross_value,blockLabel_reverse_cross_value]
      exact (blockLabel_extract_imag_pair p (g i)).symm
  · cases u <;> simp [generalBlockProj,generalBlockProduct_diag,Matrix.diagonal_apply,he]

theorem generalBlockSingleProj_eq {n e : ℕ} (g : Fin n → BlockLabel e) (a : Fin e) :
    generalBlockProj g (some (.inl a)) =
      generalBlockProduct g a a -
        ∑ p : BlockPair e × Bool, if a = p.1.1.1 ∨ a = p.1.1.2
          then generalBlockProj g (some (.inr p)) else 0 := by
  ext i j
  have hEval (p : BlockPair e × Bool) :
      (if a = p.1.1.1 ∨ a = p.1.1.2 then generalBlockProj g (some (.inr p)) else 0) i j =
      if a = p.1.1.1 ∨ a = p.1.1.2 then generalBlockProj g (some (.inr p)) i j else 0 := by
    split <;> simp [*]
  by_cases he : i = j
  · subst j
    simp_rw [Matrix.sub_apply,Matrix.sum_apply,hEval]
    simp only [generalBlockProj,generalBlockProduct_diag,Matrix.diagonal_apply_eq]
    rw [blockLabel_diag_value]
    abel
  · simp_rw [Matrix.sub_apply,Matrix.sum_apply,hEval]
    simp [generalBlockProj,generalBlockProduct_diag,Matrix.diagonal_apply,he]

theorem generalBlockProj_mem {n e : ℕ} (g : Fin n → BlockLabel e) (b : BlockLabel e) :
    generalBlockProj g b ∈ productWithIdentitySpan (Submodule.span ℂ (Set.range (generalBlockA g))) := by
  classical
  let E := Submodule.span ℂ (Set.range (generalBlockA g))
  let S := productWithIdentitySpan E
  have hm (a b : Fin e) : generalBlockProduct g a b ∈ S :=
    Submodule.subset_span (Or.inr ⟨_,Submodule.subset_span (Set.mem_range_self a),
      _,Submodule.subset_span (Set.mem_range_self b),rfl⟩)
  have hpair (p : BlockPair e) (u : Bool) : generalBlockProj g (some (.inr (p,u))) ∈ S := by
    rw [generalBlockPairProj_eq]
    cases u
    · exact S.smul_mem _ (S.add_mem (hm _ _) (hm _ _))
    · exact S.smul_mem _ (S.sub_mem (hm _ _) (hm _ _))
  have hsingle (a : Fin e) : generalBlockProj g (some (.inl a)) ∈ S := by
    rw [generalBlockSingleProj_eq]
    apply S.sub_mem (hm _ _) (S.sum_mem _)
    intro p _
    split
    · exact hpair p.1 p.2
    · exact S.zero_mem
  cases b with
  | some b =>
    rcases b with a | ⟨p,u⟩
    · exact hsingle a
    · exact hpair p u
  | none =>
    have hone : (1 : Square n) ∈ S := Submodule.subset_span (Or.inl (by simp))
    have hrest : (∑ b : Fin e ⊕ (BlockPair e × Bool), generalBlockProj g (some b)) ∈ S := by
      apply S.sum_mem
      intro b _
      rcases b with a | ⟨p,u⟩
      · exact hsingle a
      · exact hpair p u
    have h0 : generalBlockProj g none =
        1 - ∑ b : Fin e ⊕ (BlockPair e × Bool), generalBlockProj g (some b) := by
      have hh := generalBlockProj_sum g
      rw [Fintype.sum_option] at hh
      rw [← hh]
      abel
    rw [h0]
    exact S.sub_mem hone hrest

#print axioms generalBlockProj_mem

end Vienna14
