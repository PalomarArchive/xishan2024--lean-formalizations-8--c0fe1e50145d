module
public import Vienna35.ThirteenGraphState
public import Vienna35.GraphPhysicalSplit

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix

/-- A concrete finite-field graph, with an injective cross-cut map at every
balanced cut, gives a normalized physical pure AME state. -/
theorem ame_of_pureGraph {F : Type} [Field F] [Fintype F] {n q : ℕ}
    (hq : 0 < q) (a : Fin q ≃ F) (P : FieldPhase F)
    (G : Fin n → Fin n → F) (hG : ∀ i j, G i j = G j i)
    (hinj : ∀ S : Finset (Fin n), S.card = n/2 →
      Function.Injective
        (fun v : (↥S → F) => graphCutMatrix G Subtype.val
          (fun j : {j : Fin n // j ∉ S} => j.val) *ᵥ v)) :
    ∃ v : Config n q → ℂ, AME v := by
  classical
  let v : Config n q → ℂ := fun x =>
    graphPhysicalVector P (Thirteen.graphNormal q n) G 0 (a ∘ x)
  have hcut (S : Finset (Fin n)) (hS : S.card = n / 2) :
      cutDensity v S = (((q ^ S.card : ℕ) : ℂ)⁻¹) • 1 := by
    let A := ↥S
    let B := {j : Fin n // j ∉ S}
    letI : Fintype (B → F) := @Pi.instFintype B (fun _ => F) (fun a b => Classical.propDecidable (a = b)) inferInstance (fun _ => inferInstance)
    let e : A ⊕ B ≃ Fin n := Equiv.sumCompl (fun i => i ∈ S)
    let ea : LocalConfig q S ≃ (A → F) := Equiv.piCongrRight (fun _ => a)
    let eb : ComplementConfig q S ≃ (B → F) := Equiv.piCongrRight (fun _ => a)
    let L : A → Fin n := Subtype.val
    let R : B → Fin n := Subtype.val
    let M := graphCutMatrix G L R
    let U := splitGraphVector P (Thirteen.graphNormal q n)
      (graphQuadraticAlong G L) (graphQuadraticAlong G R) (fun z => M *ᵥ z) 0
    have hv (x : LocalConfig q S) (y : ComplementConfig q S) :
        v ((cutEquiv S).symm (x,y)) = U (ea x,eb y) := by
      unfold v
      rw [graphPhysicalVector_split P _ G hG e]
      have hl : (a ∘ (cutEquiv S).symm (x,y)) ∘ e ∘ Sum.inl = ea x := by
        funext j
        exact congrArg a (congrFun (congrArg Prod.fst ((cutEquiv S).apply_symm_apply (x,y))) j)
      have hr : (a ∘ (cutEquiv S).symm (x,y)) ∘ e ∘ Sum.inr = eb y := by
        funext j
        exact congrArg a (congrFun (congrArg Prod.snd ((cutEquiv S).apply_symm_apply (x,y))) j)
      rw [hl,hr]
      change splitGraphVector P _ (fun z => graphQuadraticAlong G L z + dotProduct (0 : A → F) z)
        (graphQuadraticAlong G R) (fun z => M *ᵥ z) (0 : B → F) _ = _
      simp [U]
    ext x y
    change (∑ t : ComplementConfig q S, v ((cutEquiv S).symm (x,t)) *
      star (v ((cutEquiv S).symm (y,t)))) = _
    simp_rw [hv]
    rw [Equiv.sum_comp eb (fun t => U (ea x,t) * star (U (ea y,t)))]
    change crossReduction U U (ea x) (ea y) = _
    unfold U
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    have hsplit := splitGraph_crossReduction P (Thirteen.graphNormal q n)
      (graphQuadraticAlong G L) (graphQuadraticAlong G L) (graphQuadraticAlong G R)
      (fun z => M *ᵥ z) (0 : B → F) 0 (ea x) (ea y)
    refine hsplit.trans ?_
    by_cases hxy : x = y
    · subst y
      have hcard : Fintype.card (B → F) = q ^ (n-S.card) := by
        have hF : Fintype.card F = q := (Fintype.card_congr a).symm.trans (Fintype.card_fin q)
        have hB : Fintype.card B = n-S.card := by
          change Fintype.card {j : Fin n // j ∉ S} = _
          calc
            _ = Fintype.card ↥(Sᶜ : Finset (Fin n)) := by
              exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm))
            _ = _ := by simp [Finset.card_compl]
        rw [← Nat.card_eq_fintype_card,Nat.card_fun,
          Nat.card_eq_fintype_card (α := F),Nat.card_eq_fintype_card (α := B),hF,hB]
      simp only [sub_self,Pi.zero_apply,add_zero,show (fun _ : B => (0 : F)) = 0 from rfl,
        ite_true,P.zero,mul_one,hcard]
      exact Thirteen.graphNormal_cut_value q n S.card (n-S.card) hq.ne' (by omega)
    · have hM : (fun i => (M *ᵥ ea x) i - (M *ᵥ ea y) i + ((0 : B → F) i - (0 : B → F) i)) ≠ 0 := by
        intro h
        apply hxy
        apply ea.injective
        apply hinj S hS
        funext i
        have hi := congrFun h i
        exact sub_eq_zero.mp (by simpa using hi)
      rw [if_neg hM, if_neg hxy, mul_zero, mul_zero]
  have hpos : 0 < ((Finset.univ : Finset (Fin n)).powersetCard (n/2)).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (by simp; omega)
  obtain ⟨S,hs⟩ := Finset.card_pos.mp hpos
  exact ⟨v,unit_of_cutDensity hq v S (hcut S (Finset.mem_powersetCard.mp hs).2),hcut⟩

#print axioms Vienna35.ame_of_pureGraph
end
end Vienna35
