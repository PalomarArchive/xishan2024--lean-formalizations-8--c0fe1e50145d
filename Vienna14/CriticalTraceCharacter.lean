module
public import Vienna14.OuterRootParameterization
public section
noncomputable section
namespace Vienna14
open MvPolynomial
theorem purePower_real_character_positive_iff {κ : Type*} [Fintype κ]
    (q : ℕ) (g : κ → MvPolynomial κ ℝ) (W : MvPolynomial κ ℝ) :
    (∃ χ : (MvPolynomial κ ℝ ⧸ purePowerIdeal q g) →ₐ[ℝ] ℝ,
      0 < χ (Ideal.Quotient.mk _ W)) ↔
    ∃ x : κ → ℝ, (∀ i, x i ^ q = eval x (g i)) ∧ 0 < eval x W := by
  constructor
  · rintro ⟨χ,hχ⟩
    let Q := Ideal.Quotient.mkₐ ℝ (purePowerIdeal q g)
    let x := fun i => χ (Q (X i))
    have he : χ.comp Q = aeval x := by
      ext i
      change χ (Q (X i)) = aeval x (X i)
      rw [aeval_X]
    refine ⟨x, ?_, ?_⟩
    · intro i
      have hrel : Q (X i ^ q - g i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
      have H := congrArg χ hrel
      change (χ.comp Q) _ = χ 0 at H
      rw [he,map_zero,map_sub,map_pow,aeval_X,sub_eq_zero] at H
      exact H
    · change 0 < (aeval x) W
      rw [← he]
      exact hχ
  · rintro ⟨x,hx,hW⟩
    refine ⟨purePowerRealCharacter q g x hx, ?_⟩
    rwa [purePowerRealCharacter_mk]
#print axioms purePower_real_character_positive_iff
end Vienna14

