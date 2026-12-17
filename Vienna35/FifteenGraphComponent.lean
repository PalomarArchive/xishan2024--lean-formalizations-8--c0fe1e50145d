module
public import Vienna35.FifteenPhysicalRank
public import Vienna35.FifteenSharedTensor
public import Vienna35.ThirteenSingleMixtures

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped BigOperators Matrix Classical
open Matrix

def graphBranch15 {F : Type} [Field F] [Fintype F] {q : Nat}
    (g : GraphInput) (decode : Nat → F) (a : Fin q ≃ F) (P : FieldPhase F)
    (z : Fin g.labels.length → F) (x : Config 15 q) : ℂ :=
  graphPhysicalVector P (Thirteen.graphNormal q 15) (fun i j => decode (graphCoeff g i j))
    (Thirteen.graphLabel (fun i j => decode (graphLabelCoeff g i j)) z) (a ∘ x)

def graphCutState15 {F : Type} [Field F] [Fintype F]
    (g : GraphInput) (decode : Nat → F) (q : Nat) (P : FieldPhase F)
    (S : Finset (Fin 15)) :
    GraphCutState F ↥S {i : Fin 15 // i ∉ S} (Fin g.labels.length → F) :=
  let G := fun i j => decode (graphCoeff g i j)
  let L := fun i j => decode (graphLabelCoeff g i j)
  ⟨P,Thirteen.graphNormal q 15,
    graphQuadraticAlong G Subtype.val,graphQuadraticAlong G Subtype.val,
    physicalCut g decode S,
    fun z i => Thirteen.graphLabel L z i.val,fun z i => Thirteen.graphLabel L z i.val⟩

theorem cutCross_chart15 {X Y : Type} {d : Nat} [Fintype Y]
    (S : Finset (Fin 15)) (R : LocalConfig d S ≃ X) (T : ComplementConfig d S ≃ Y)
    (u : Config 15 d → ℂ) (v : X × Y → ℂ)
    (he : ∀ x y, u ((cutEquiv S).symm (x,y)) = v (R x,T y))
    (x x' : LocalConfig d S) :
    cutCross u u S x x' = crossReduction v v (R x) (R x') := by
  unfold cutCross crossReduction
  simp_rw [Function.comp_apply,he]
  exact Equiv.sum_comp T (fun y => v (R x,y) * star (v (R x',y)))

theorem graphBranch15_cross {F : Type} [Field F] [Fintype F] {q : Nat}
    (g : GraphInput) (decode : Nat → F) (a : Fin q ≃ F) (P : FieldPhase F)
    (hG : ∀ i j, graphCoeff g i j = graphCoeff g j i)
    (z : Fin g.labels.length → F) (S : Finset (Fin 15)) (x y : LocalConfig q S) :
    cutCross (graphBranch15 g decode a P z) (graphBranch15 g decode a P z) S x y =
      crossReduction ((graphCutState15 g decode q P S).state z)
        ((graphCutState15 g decode q P S).state z) (a ∘ x) (a ∘ y) := by
  classical
  let ea : LocalConfig q S ≃ (↥S → F) := Equiv.piCongrRight (fun _ => a)
  let eb : ComplementConfig q S ≃ ({i : Fin 15 // i ∉ S} → F) :=
    Equiv.piCongrRight (fun _ => a)
  apply cutCross_chart15 S ea eb
  intro x t
  let e : ↥S ⊕ {i : Fin 15 // i ∉ S} ≃ Fin 15 := Equiv.sumCompl (fun i => i ∈ S)
  unfold graphBranch15
  rw [graphPhysicalVector_split _ _ _ (fun i j => congrArg decode (hG i j)) e]
  have hl : (a ∘ (cutEquiv S).symm (x,t)) ∘ e ∘ Sum.inl = ea x := by
    funext i
    exact congrArg a (congrFun (congrArg Prod.fst ((cutEquiv S).apply_symm_apply (x,t))) i)
  have hr : (a ∘ (cutEquiv S).symm (x,t)) ∘ e ∘ Sum.inr = eb t := by
    funext i
    exact congrArg a (congrFun (congrArg Prod.snd ((cutEquiv S).apply_symm_apply (x,t))) i)
  rw [hl,hr]
  rfl

theorem graphBranch15_response {F : Type} [Field F] [Fintype F] {q : Nat}
    (g : GraphInput) (decode : Nat → F) (P : FieldPhase F)
    (S : Finset (Fin 15)) (z : Fin g.labels.length → F) (d : ↥S → F) :
    dotProduct ((graphCutState15 g decode q P S).za z) d =
      dotProduct (physicalLabels g decode S *ᵥ d) z := by
  change dotProduct ((physicalLabels g decode S)ᵀ *ᵥ z) d = _
  simpa only [one_smul,one_mul,cutResponse]
    using label_pairing_of_kernel_multiple (physicalLabels g decode S) d z (1 : F)

theorem fullLabel_phase_zero {F K : Type} [Field F] [Fintype F] [Fintype K] [DecidableEq K]
    (P : FieldPhase F) (r : K → F) (hr : r ≠ 0) :
    (∑ z : K → F, P.χ (dotProduct r z)) = 0 := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, r i = 0 from fun h => hr (funext h))
  have ht : ∃ t, P.χ t ≠ 1 := by
    by_contra! he
    have hz := P.sum_zero
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hz
    exact (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card F ≠ 0)) hz
  obtain ⟨t,ht⟩ := ht
  let χ : AddChar (K → F) ℂ := {
    toFun := fun z => P.χ (dotProduct r z)
    map_zero_eq_one' := by simp [P.zero]
    map_add_eq_mul' x y := by rw [dotProduct_add,P.add] }
  have hχ : χ ≠ 1 := by
    intro he
    have hz := congrArg (fun f : AddChar (K → F) ℂ => f (Pi.single i (t/r i))) he
    change P.χ (r ⬝ᵥ Pi.single i (t/r i)) = 1 at hz
    rw [dotProduct_single, mul_comm (r i), div_mul_cancel₀ _ hi] at hz
    exact ht hz
  exact AddChar.sum_eq_zero_of_ne_one hχ

theorem graphBranch15_mixture {F : Type} [Field F] [Fintype F] {q : Nat}
    {J : Type} [Fintype J]
    (g : GraphInput) (decode : Nat → F) (a : Fin q ≃ F) (P : FieldPhase F)
    (hq : q ≠ 0) (hG : ∀ i j, graphCoeff g i j = graphCoeff g j i)
    (S : Finset (Fin 15)) (hS : S.card = 7)
    (z : J → Fin g.labels.length → F) (w : J → ℂ) (hw : ∑ j,w j = 1)
    (hcancel : ∀ d : ↥S → F, d ≠ 0 → physicalCut g decode S *ᵥ d = 0 →
      (∑ j,w j * P.χ (dotProduct (physicalLabels g decode S *ᵥ d) (z j))) = 0)
    (x y : LocalConfig q S) :
    (∑ j, w j * cutCross (graphBranch15 g decode a P (z j))
      (graphBranch15 g decode a P (z j)) S x y) = uniformCutEntry S x y := by
  classical
  let D₀ := graphCutState15 g decode q P S
  let D : GraphCutState F ↥S {i : Fin 15 // i ∉ S} J :=
    { D₀ with za := D₀.za ∘ z, zb := D₀.zb ∘ z }
  have hD (d : ↥S → F) (hd : d ≠ 0) (hh : D.cut *ᵥ d = 0) :
      (∑ j,w j * D.phase.χ (dotProduct (D.za j) d)) = 0 := by
    calc
      _ = (∑ j,w j * P.χ (dotProduct (physicalLabels g decode S *ᵥ d) (z j))) := by
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (fun t => w j * P.χ t) (graphBranch15_response (q := q) g decode P S (z j) d)
      _ = 0 := hcancel d hd hh
  have hmain := Thirteen.singleCut_uniform_decEq D w hw hD (a ∘ x) (a ∘ y)
  have hcard : Fintype.card ({i : Fin 15 // i ∉ S} → F) = q^8 := by
    have hf : Fintype.card F = q := (Fintype.card_congr a).symm.trans (Fintype.card_fin q)
    simp [Fintype.card_subtype_compl,hf,hS]
  have hn : D.norm * star D.norm * (Fintype.card ({i : Fin 15 // i ∉ S} → F) : ℂ) =
      (((q^7 : Nat) : ℂ)⁻¹) := by
    rw [hcard]
    exact Thirteen.graphNormal_cut_value q 15 7 8 hq rfl
  rw [hn] at hmain
  simp_rw [graphBranch15_cross g decode a P hG]
  change (∑ j, w j * crossReduction (D.state j) (D.state j) (a ∘ x) (a ∘ y)) = _
  rw [hmain]
  have he : a ∘ x = a ∘ y ↔ x=y := by
    constructor
    · intro h
      funext i
      exact a.injective (congrFun h i)
    · exact fun h => congrArg (a ∘ ·) h
  simp [he,uniformCutEntry,hS]

#print axioms Vienna35.Fifteen.graphBranch15_mixture
end
end Vienna35.Fifteen
