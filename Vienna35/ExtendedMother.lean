module
public import Vienna35.ExtendedCode
public import Vienna35.AME

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical Matrix

def fieldLetters (F : Type*) [Fintype F] : F ≃ Fin (Fintype.card F) :=
  Fintype.equivFin F

def extendedMotherState {F : Type*} [Field F] [Fintype F] (k : ℕ)
    (points : Fin (2*k) ↪ Option F) : Config (2*k) (Fintype.card F) → ℂ :=
  codeVector (fun u => fieldLetters F ∘ extendedCode k points u)
    (((Real.sqrt ((Fintype.card F : ℝ)^k))⁻¹ : ℝ) : ℂ)

theorem cutDensity_extendedMother {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : 0 < k) (points : Fin (2*k) ↪ Option F) (S : Finset (Fin (2*k))) (hS : S.card = k) :
    cutDensity (extendedMotherState k points) S =
      (((Fintype.card F ^ S.card : ℕ) : ℂ)⁻¹) • 1 := by
  let A := ↥S
  let B := {i : Fin (2*k) // i ∉ S}
  let d := Fintype.card F
  let eA : Fintype.card A = k := by simp [A, hS]
  let eB : Fintype.card B = k := by
    simp [B, Fintype.card_subtype_compl, hS]
    omega
  let e : A ⊕ B ≃ Fin (2*k) :=
    Equiv.sumCompl (fun i : Fin (2*k) => i ∈ S)
  let points' : A ⊕ B ↪ Option F := e.toEmbedding.trans points
  let α : (A → F) ≃ LocalConfig d S :=
    Equiv.arrowCongr (Equiv.refl _) (fieldLetters F)
  let β : (B → F) ≃ ComplementConfig d S :=
    Equiv.arrowCongr (Equiv.refl _) (fieldLetters F)
  ext a a'
  obtain ⟨i,rfl⟩ := α.surjective a
  obtain ⟨j,rfl⟩ := α.surjective a'
  let x := fun u : Fin k → F =>
    (extendedCode k (points' ∘ Sum.inl) u, extendedCode k (points' ∘ Sum.inr) u)
  let q : ℝ := (d : ℝ)^k
  let w : ℂ := ((Real.sqrt q)⁻¹ : ℝ)
  have hrel (a : A → F) (b : B → F) :
    extendedMotherState k points ((cutEquiv S).symm (α a, β b)) = codeVector x w (a,b) := by
    unfold extendedMotherState codeVector
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    apply propext
    rw [← (cutEquiv S).apply_eq_iff_eq, Equiv.apply_symm_apply]
    change ((fieldLetters F ∘ extendedCode k points u) ∘ Subtype.val,
         (fieldLetters F ∘ extendedCode k points u) ∘ Subtype.val) = (α a,β b) ↔ x u = (a,b)
    change (α (x u).1, β (x u).2) = (α a, β b) ↔ x u = (a,b)
    change (α.prodCongr β) (x u) = (α.prodCongr β) (a,b) ↔ x u = (a,b)
    exact (α.prodCongr β).apply_eq_iff_eq
  change (∑ b : ComplementConfig d S,
    extendedMotherState k points ((cutEquiv S).symm (α i,b)) *
      star (extendedMotherState k points ((cutEquiv S).symm (α j,b)))) = _
  rw [← Equiv.sum_comp β]
  simp_rw [hrel]
  change crossReduction (codeVector x w) (codeVector x w) i j = _
  have hred := extendedCode_cut hk eA eB points' i j
  dsimp only at hred
  have hs (f g : (A → F) × (B → F) → ℂ) (a b : Fintype (B → F)) :
      @crossReduction _ _ a f g i j = @crossReduction _ _ b f g i j := by
    rw [Subsingleton.elim a b]
  have hr : crossReduction (codeVector x w) (codeVector x w) i j =
      if i = j then (q : ℂ)⁻¹ else 0 := (hs _ _ _ _).trans hred
  rw [hr]
  by_cases h : i = j
  · subst j
    simp [hS, Matrix.one_apply, q, d]
  · have h' : α i ≠ α j := fun e => h (α.injective e)
    simp [h, h', Matrix.one_apply]


/-- Concrete even-party mother states up to q+1 coordinates, from extended RS. -/
theorem exists_even_extended_mother (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (hk : 0 < k) (hsize : 2*k ≤ Fintype.card F + 1) :
    ∃ v : Config (2*k) (Fintype.card F) → ℂ, AME v := by
  let hsize' : 2*k ≤ Fintype.card (Option F) := by simpa using hsize
  let points := (Fin.castLEEmb hsize').trans (Fintype.equivFin (Option F)).symm.toEmbedding
  let v := extendedMotherState k points
  have hcut (S : Finset (Fin (2*k))) (hS : S.card = (2*k)/2) :
    cutDensity v S = (((Fintype.card F ^ S.card : ℕ) : ℂ)⁻¹) • 1 :=
    cutDensity_extendedMother hk points S (by omega)
  refine ⟨v, ⟨?_, hcut⟩⟩
  have hcards : 0 < ((Finset.univ : Finset (Fin (2*k))).powersetCard k).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (by simp; omega)
  obtain ⟨S,hS⟩ := Finset.card_pos.mp hcards
  have hScard := (Finset.mem_powersetCard.mp hS).2
  have htrace := congrArg Matrix.trace (hcut S (by omega))
  rw [cutDensity, trace_reduction, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    localConfig_card] at htrace
  simp only [Function.comp_apply] at htrace
  rw [Equiv.sum_comp (cutEquiv S).symm (fun x => (Complex.normSq (v x) : ℂ))] at htrace
  have hq : (((Fintype.card F ^ S.card : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast pow_ne_zero S.card Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hq] at htrace
  exact_mod_cast htrace

#print axioms Vienna35.cutDensity_extendedMother
#print axioms Vienna35.exists_even_extended_mother
end
end Vienna35
