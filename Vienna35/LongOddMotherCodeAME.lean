module
public import Vienna35.LongOddMotherProjector
public import Vienna35.LongOddMotherWeylCut

@[expose] public section
namespace Vienna35.LongOddMother
noncomputable section
open Matrix
open scoped BigOperators Matrix Classical

variable {F : Type} [Field F] [Fintype F]

def labelSupport {n : ℕ} (v : WeylLabels (Fin n) F) : Finset (Fin n) :=
  Finset.univ.filter fun i => v.1 i ≠ 0 ∨ v.2 i ≠ 0

def CodeDistance {n : ℕ} (C : CodeGroup (Fin n) F) (k : ℕ) : Prop :=
  ∀ c : C, c ≠ 0 → k < (labelSupport c.val).card

theorem weight_has_outside {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    {v : WeylLabels (Fin n) F} (hw : k < (labelSupport v).card) :
    ∃ i : Fin n, i ∉ S ∧ (v.1 i ≠ 0 ∨ v.2 i ≠ 0) := by
  by_contra! h
  have hsub : labelSupport v ⊆ S := by
    intro i hi
    by_contra hs
    exact (Finset.mem_filter.mp hi).2.elim (fun hz => hz (h i hs).1) (fun hz => hz (h i hs).2)
  exact (not_lt_of_ge (by rw [← hS]; exact Finset.card_le_card hsub)) hw

theorem codeProjector_cut {n : ℕ} (P : FieldPhase F) (C : CodeGroup (Fin n) F) [Fintype C]
    (hd : CodeDistance C (n/2)) (S : Finset (Fin n)) (hS : S.card = n/2) (x y : ↥S → F) :
    ∑ t : {j : Fin n // j ∉ S} → F, codeProjector P C
      (fieldCutJoin (F := F) S (x,t)) (fieldCutJoin (F := F) S (y,t)) =
    (Fintype.card C : ℂ)⁻¹ *
      (Fintype.card ({j : Fin n // j ∉ S} → F) : ℂ) * (if x=y then 1 else 0) := by
  simp only [codeProjector,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,codeWeyl]
  rw [← Finset.mul_sum,Finset.sum_comm]
  change (Fintype.card C : ℂ)⁻¹ * (∑ c : C, weylCutTrace P c.val.1 c.val.2 S x y) = _
  have hterm (c : C) : weylCutTrace P c.val.1 c.val.2 S x y =
      if c = 0 then (Fintype.card ({j : Fin n // j ∉ S} → F) : ℂ) * (if x=y then 1 else 0) else 0 := by
    by_cases hc : c = 0
    · subst c
      simp only [AddSubgroup.coe_zero,Prod.fst_zero,Prod.snd_zero,ite_true,weylCutTrace,
        weyl_zero,Matrix.one_apply]
      have he (t : {j : Fin n // j ∉ S} → F) :
          fieldCutJoin (F := F) S (x,t) = fieldCutJoin S (y,t) ↔ x = y := by
        exact (fieldCutJoin (F := F) S).apply_eq_iff_eq.trans (by simp)
      simp_rw [he]
      simp [nsmul_eq_mul]
    · obtain ⟨i,hi,ha⟩ := weight_has_outside hS (hd c hc)
      rw [weyl_cut_zero P _ _ S x y i hi ha,if_neg hc]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_assoc]

/-- A full-size isotropic additive code with minimum site weight above half
the length gives the actual AME amplitude, without any graph-form premise. -/
theorem ame_of_isotropic_code {n q : ℕ} (P : FieldPhase F) (C : CodeGroup (Fin n) F)
    [Fintype C] (h2 : (2:F) ≠ 0) (hC : Isotropic C)
    (hcard : Fintype.card C = Fintype.card (Fin n → F))
    (hq : 0 < q) (alphabet : Fin q ≃ F) (hd : CodeDistance C (n/2)) :
    ∃ v : Config n q → ℂ, AME v := by
  obtain ⟨u,hu⟩ := codeProjector_pure P h2 C hC hcard
  let v : Config n q → ℂ := fun x => u (alphabet ∘ x)
  have hcut (S : Finset (Fin n)) (hS : S.card = n/2) :
      cutDensity v S = (((q^S.card : ℕ) : ℂ)⁻¹) • 1 := by
    ext x y
    let ea : LocalConfig q S ≃ (↥S → F) := Equiv.piCongrRight (fun _ => alphabet)
    let B := {j : Fin n // j ∉ S}
    let eb : ComplementConfig q S ≃ (B → F) := Equiv.piCongrRight (fun _ => alphabet)
    have he (r : LocalConfig q S) (t : ComplementConfig q S) :
        alphabet ∘ (cutEquiv S).symm (r,t) = fieldCutJoin (F := F) S (ea r,eb t) := by
      funext j
      by_cases hj : j ∈ S <;>
        simp [cutEquiv,fieldCutJoin,Function.comp_apply,Equiv.piEquivPiSubtypeProd_symm_apply,hj,ea,eb]
    change (∑ t : ComplementConfig q S, v ((cutEquiv S).symm (x,t)) *
      star (v ((cutEquiv S).symm (y,t)))) = _
    simp only [v,he,← hu,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    rw [Equiv.sum_comp eb (fun t => codeProjector P C
      (fieldCutJoin (F := F) S (ea x,t)) (fieldCutJoin (F := F) S (ea y,t)))]
    rw [codeProjector_cut P C hd S hS (ea x) (ea y)]
    simp only [ea.apply_eq_iff_eq]
    congr 1
    have hF : Fintype.card F = q := (Fintype.card_congr alphabet).symm.trans (Fintype.card_fin q)
    have hB : Fintype.card B = n-S.card := by
      calc
        _ = Fintype.card ↥(Sᶜ : Finset (Fin n)) :=
          Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm))
        _ = _ := by simp
    rw [hcard, Fintype.card_fun, hF, Fintype.card_fin,
      ← Nat.card_eq_fintype_card (α := B → F),Nat.card_fun,
      Nat.card_eq_fintype_card (α := F),Nat.card_eq_fintype_card (α := B),hF,hB]
    push_cast
    have hqe : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hp : (q:ℂ)^n = (q:ℂ)^S.card * (q:ℂ)^(n-S.card) :=
      (congrArg (fun z : ℕ => (q:ℂ)^z) (show n = S.card+(n-S.card) by omega)).trans
        (pow_add _ _ _)
    rw [hp, mul_inv, mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hqe),mul_one]
  obtain ⟨S,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := n/2) (by simp; omega)
  exact ⟨v,unit_of_cutDensity hq v S (hcut S hS.2),hcut⟩

#print axioms ame_of_isotropic_code
end
end Vienna35.LongOddMother
