module
public import Vienna35.GraphProductCut

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
open Matrix

variable {I : Type} [Fintype I]

theorem crossReduction_pi_prod {A B : I → Type} [∀ i,Fintype (B i)]
    (u : ∀ i, A i × B i → ℂ) (a b : ∀ i, A i) :
    crossReduction
      (fun t : (∀ i, A i) × (∀ i, B i) => ∏ i, u i (t.1 i,t.2 i))
      (fun t : (∀ i, A i) × (∀ i, B i) => ∏ i, u i (t.1 i,t.2 i)) a b
      = ∏ i, crossReduction (u i) (u i) (a i) (b i) := by
  simp only [crossReduction, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (t : B i) => u i (a i,t) * star (u i (b i,t)))).symm

theorem graphCut_cross_decEq {F A B J : Type} [Field F] [Fintype F] [Fintype A] [Fintype B] [DecidableEq B] [Fintype J]
    (D : GraphCutState F A B J) (j : J) (a a' : A → F) :
    crossReduction (D.state j) (D.state j) a a' =
      if D.cut *ᵥ (a-a') = 0 then
        D.norm * star D.norm * (Fintype.card (B → F) : ℂ) *
          D.phase.χ (D.qa a - D.qa a') * D.phase.χ (dotProduct (D.za j) (a-a')) else 0 := by
  have h := GraphCutState.cross D j a a'
  unfold GraphCutState.base at h
  have hB : (@Pi.instFintype B (fun _ => F) (Classical.decEq B) _ _) =
      (inferInstance : Fintype (B → F)) := Subsingleton.elim _ _
  rw [hB] at h
  by_cases hK : D.cut *ᵥ (a-a') = 0 <;> simpa only [hK,ite_true,ite_false] using h

variable {F : I → Type} [∀ i, Field (F i)] [∀ i,Fintype (F i)]

theorem graphPi_uniform_decEq {A B J : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype J]
    (D : ∀ i, GraphCutState (F i) A B J)
    (w : J → ℂ) (hw : ∑ j, w j = 1)
    (hcancel : ∀ (d : ∀ i, A → F i), (∀ i, (D i).cut *ᵥ d i = 0) →
      (∃ i, d i ≠ 0) →
      (∑ j, w j * ∏ i, (D i).phase.χ (dotProduct ((D i).za j) (d i))) = 0)
    (a b : ∀ i, A → F i) :
    (∑ j, w j * ∏ i, crossReduction ((D i).state j) ((D i).state j) (a i) (b i)) =
      if a = b then ∏ i, ((D i).norm * star (D i).norm *
        (Fintype.card (B → F i) : ℂ)) else 0 := by
  simp_rw [graphCut_cross_decEq]
  by_cases h : a = b
  · subst b
    simp only [sub_self,mulVec_zero,ite_true,dotProduct_zero,FieldPhase.zero,mul_one]
    rw [← Finset.sum_mul,hw,one_mul]
  · rw [ite_eq_right h]
    by_cases hcut : ∀ i, (D i).cut *ᵥ (a i-b i) = 0
    · simp_rw [hcut,ite_true,Finset.prod_mul_distrib]
      have hne : ∃ i, a i-b i ≠ 0 := by
        by_contra! hn
        exact h (funext fun i => sub_eq_zero.mp (hn i))
      calc
        _ = ((∏ i, (D i).norm) * (∏ i, star (D i).norm) *
            (∏ i, (Fintype.card (B → F i) : ℂ)) *
            (∏ i, (D i).phase.χ ((D i).qa (a i) - (D i).qa (b i)))) *
            ∑ j, w j * ∏ i, (D i).phase.χ (dotProduct ((D i).za j) (a i-b i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hcancel _ hcut hne,mul_zero]
    · push Not at hcut
      obtain ⟨i,hi⟩ := hcut
      apply Finset.sum_eq_zero
      intro j _
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi),mul_zero]

#print axioms crossReduction_pi_prod
#print axioms graphPi_uniform_decEq
end
end Vienna35
