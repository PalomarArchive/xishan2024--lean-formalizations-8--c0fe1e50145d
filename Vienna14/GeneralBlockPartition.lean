module
public import Vienna14.GeneralBlockSpan

@[expose] public section
namespace Vienna14

def blockCeil (n d : ℕ) : ℕ := (n+d-1)/d

def blockNonzeroLabelEquiv (e : ℕ) : Fin e ⊕ (BlockPair e × Bool) ≃ Fin e × Fin e where
  toFun
    | .inl i => (i,i)
    | .inr (p,false) => p.1
    | .inr (p,true) => (p.1.2,p.1.1)
  invFun ab :=
    if h : ab.1 = ab.2 then .inl ab.1
    else if hlt : ab.1 < ab.2 then .inr (⟨ab,hlt⟩,false)
    else .inr (⟨(ab.2,ab.1),lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩,true)
  left_inv x := by
    rcases x with i | ⟨p,u⟩
    · simp
    · cases u
      · simp [p.property.ne,p.property]
      · simp [p.property.ne',not_lt_of_gt p.property]
  right_inv x := by
    obtain ⟨i,j⟩ := x
    dsimp
    by_cases h : i = j
    · simp [h]
    · by_cases hlt : i < j <;> simp [h,hlt]

noncomputable def blockNonzeroIndex (e : ℕ) : Fin e ⊕ (BlockPair e × Bool) ≃ Fin (e*e) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans
    (finSumFinEquiv.trans (finCongr (by
      simpa using Fintype.card_congr (blockNonzeroLabelEquiv e))))

noncomputable def blockLabelIndex (e : ℕ) : BlockLabel e ≃ Fin (e*e+1) :=
  (Equiv.optionCongr (blockNonzeroIndex e)).trans (finSuccEquiv _).symm

theorem blockLabelIndex_single (e : ℕ) (a : Fin e) :
    (blockLabelIndex e (some (.inl a))).val = a.val + 1 := by
  simp [blockLabelIndex,blockNonzeroIndex,finSumFinEquiv_apply_left]

noncomputable def cyclicGeneralBlock (n e : ℕ) (i : Fin n) : BlockLabel e :=
  (blockLabelIndex e).symm ⟨i.val % (e*e+1),Nat.mod_lt _ (by omega)⟩

theorem cyclicGeneralBlock_contains_basis {n e : ℕ} (hne : e < n) (a : Fin e) :
    ∃ i, cyclicGeneralBlock n e i = some (.inl a) := by
  let j := blockLabelIndex e (some (.inl a))
  have hj : j.val < n := by
    have ha := a.isLt
    change (blockLabelIndex e (some (.inl a))).val < n
    rw [blockLabelIndex_single]
    omega
  refine ⟨⟨j.val,hj⟩,(blockLabelIndex e).injective ?_⟩
  simp only [cyclicGeneralBlock, Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem cyclicGeneralBlock_fiber_le (n e : ℕ) (b : BlockLabel e) :
    Fintype.card {i : Fin n // cyclicGeneralBlock n e i = b} ≤ blockCeil n (e*e+1) := by
  let d := e*e+1
  let k := blockCeil n d
  have hd : 0 < d := by dsimp [d]; omega
  have hk : n ≤ d*k := by
    have hsum := Nat.mod_add_div (n+d-1) d
    have hr := Nat.mod_lt (n+d-1) hd
    dsimp [k,blockCeil]
    omega
  let f (i : {i : Fin n // cyclicGeneralBlock n e i = b}) : Fin k :=
    ⟨i.1.val/d,(Nat.div_lt_iff_lt_mul hd).2 (i.1.isLt.trans_le (by simpa [Nat.mul_comm] using hk))⟩
  have hf : Function.Injective f := by
    intro i j h
    have hq : i.1.val / d = j.1.val / d := congrArg Fin.val h
    have ht : cyclicGeneralBlock n e i.1 = cyclicGeneralBlock n e j.1 :=
      i.property.trans j.property.symm
    have he : i.1.val % d = j.1.val % d := by
      have he := congrArg (fun l => (blockLabelIndex e l).val) ht
      simpa [cyclicGeneralBlock,d] using he
    apply Subtype.ext
    apply Fin.ext
    calc
      i.1.val = i.1.val % d + d * (i.1.val / d) := (Nat.mod_add_div _ _).symm
      _ = j.1.val % d + d * (j.1.val / d) := by rw [he,hq]
      _ = j.1.val := Nat.mod_add_div _ _
  simpa [k,d] using Fintype.card_le_of_injective f hf

theorem generalBlock_upper_witness {n e : ℕ} (hne : e < n) :
    ∃ A : Fin e → Square n, LinearIndependent ℂ A ∧ ∀ (k : ℕ) (X : Frame n k),
      Isometry X → Corrects X (Submodule.span ℂ (Set.range A)) → k ≤ blockCeil n (e*e+1) := by
  let g := cyclicGeneralBlock n e
  refine ⟨generalBlockA g,generalBlockA_linearIndependent g (cyclicGeneralBlock_contains_basis hne),?_⟩
  intro j X hX hCX
  refine block_upper_rank (generalBlockProj g) (generalBlockProj_sum g) (generalBlockProj_mem g) ?_ hX hCX
  intro b
  exact (generalBlockProj_rank g b).trans_le (cyclicGeneralBlock_fiber_le n e b)

#print axioms generalBlock_upper_witness

end Vienna14
