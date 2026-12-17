module
public import Vienna35.LongOddMotherInputCode
public import Vienna35.LongOddMotherCodeAME

@[expose] public section
namespace Vienna35.LongOddMother
noncomputable section
open Matrix
open scoped BigOperators Matrix Classical

variable {K E J : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Fintype J]

def deletedLeft (D : Finset J) : Finset (J ⊕ J) :=
  D.map ⟨Sum.inl,Sum.inl_injective⟩

def surviving (D : Finset J) : Finset (J ⊕ J) := (deletedLeft D)ᶜ

@[simp] theorem mem_surviving_right (D : Finset J) (j : J) :
    Sum.inr j ∈ surviving D := by simp [surviving,deletedLeft]

@[simp] theorem mem_surviving_left (D : Finset J) (j : J) :
    Sum.inl j ∈ surviving D ↔ j ∉ D := by simp [surviving,deletedLeft]

theorem surviving_card (D : Finset J) :
    (surviving D).card = 2*Fintype.card J - D.card := by
  simp [surviving,deletedLeft,Finset.card_compl,Fintype.card_sum,two_mul]

theorem isotropic_rename {I L : Type} [Fintype I] [Fintype L] (C : CodeGroup I K)
    (c : L ≃ I) (hC : Isotropic C) :
    Isotropic (C.map (reindexLabels c)) := by
  intro x y
  obtain ⟨u,hu,hxu⟩ := x.property
  obtain ⟨v,hv,hyv⟩ := y.property
  have H := hC ⟨u,hu⟩ ⟨v,hv⟩
  change dotProduct y.val.2 x.val.1 = dotProduct x.val.2 y.val.1
  rw [← hxu,← hyv]
  change (∑ j : L, v.2 (c j)*u.1 (c j)) = ∑ j : L, u.2 (c j)*v.1 (c j)
  rw [Equiv.sum_comp c (fun j => v.2 j*u.1 j), Equiv.sum_comp c (fun j => u.2 j*v.1 j)]
  exact H

abbrev ParentInputs (e : E ≃+ K × K) (Dp Dm : Finset J) := constrainedInputs e Dp Dm

def retainedLabels (e : E ≃+ K × K) (Dp Dm : Finset J) {n : ℕ}
    (ι : Fin n ≃ ↥(surviving (Dp ∪ Dm))) (A : Matrix J J E) :
    (J → E) →+ WeylLabels (Fin n) K :=
  (reindexLabels (fun j => (ι j).val)).comp (parentLabels A e.toAddMonoidHom)

theorem retained_isotropic (σ : E ≃+* E) (A : Matrix J J E)
    (hA : A * (A.map σ).transpose = -1) (e : E ≃+ K × K) (φ : E →+ K)
    (hφ : ∀ x y : E, φ (x*σ y) = (e y).2*(e x).1 - (e x).2*(e y).1)
    (Dp Dm : Finset J) {n : ℕ} (ι : Fin n ≃ ↥(surviving (Dp ∪ Dm))) :
    Isotropic ((ParentInputs e Dp Dm).map (retainedLabels e Dp Dm ι A)) := by
  let S := surviving (Dp ∪ Dm)
  let T := ParentInputs e Dp Dm
  let C := T.map (parentLabels A e.toAddMonoidHom)
  have hparent := parent_code_isotropic σ A hA e.toAddMonoidHom φ hφ T
  have hdel : ∀ c d : C, ∀ i ∉ S, d.val.2 i*c.val.1 i = c.val.2 i*d.val.1 i := by
    intro c d i hi
    obtain ⟨u,hu,huc⟩ := c.property
    obtain ⟨v,hv,hvd⟩ := d.property
    rw [← huc,← hvd]
    rcases i with i|i
    · have hs : i ∈ Dp ∪ Dm := by
        by_contra hn
        exact hi ((mem_surviving_left (Dp ∪ Dm) i).mpr hn)
      change (e (v i)).2*(e (u i)).1 = (e (u i)).2*(e (v i)).1
      by_cases hp : i ∈ Dp
      · simp [constrainedInput_plus (⟨u,hu⟩ : T) hp, constrainedInput_plus (⟨v,hv⟩ : T) hp]
      · have hm : i ∈ Dm := (Finset.mem_union.mp hs).resolve_left hp
        simp [constrainedInput_minus (⟨u,hu⟩ : T) hm hp,constrainedInput_minus (⟨v,hv⟩ : T) hm hp]
    · exact False.elim (hi (mem_surviving_right _ _))
  have h := isotropic_rename _ ι (deletedLines_preserve_isotropic S C hparent hdel)
  rw [AddSubgroup.map_map, AddSubgroup.map_map] at h
  exact h

theorem retained_right_injective (σ : E ≃+* E) (A : Matrix J J E)
    (hA : A * (A.map σ).transpose = -1) (e : E ≃+ K × K)
    (Dp Dm : Finset J) {n : ℕ} (ι : Fin n ≃ ↥(surviving (Dp ∪ Dm))) :
    Function.Injective (retainedLabels e Dp Dm ι A) := by
  intro u v h
  apply parent_right_injective σ A hA
  funext j
  apply e.injective
  let i := ι.symm ⟨Sum.inr j,mem_surviving_right _ _⟩
  have hei : (ι i).val = Sum.inr j := congrArg Subtype.val (ι.apply_symm_apply _)
  have h1 := congrFun (congrArg Prod.fst h) i
  have h2 := congrFun (congrArg Prod.snd h) i
  change (e (parentWord A u (ι i).val)).1 = (e (parentWord A v (ι i).val)).1 at h1
  change (e (parentWord A u (ι i).val)).2 = (e (parentWord A v (ι i).val)).2 at h2
  rw [hei] at h1 h2
  exact Prod.ext h1 h2

theorem retained_site_support {n : ℕ} (e : E ≃+ K × K) (Dp Dm : Finset J)
    (ι : Fin n ≃ ↥(surviving (Dp ∪ Dm))) (A : Matrix J J E) (u : J → E) :
    (labelSupport (retainedLabels e Dp Dm ι A u)).card =
      (Finset.univ.filter (fun i : ↥(surviving (Dp ∪ Dm)) => parentWord A u i.val ≠ 0)).card := by
  have hl (j : Fin n) : j ∈ labelSupport (retainedLabels e Dp Dm ι A u) ↔
      parentWord A u (ι j).val ≠ 0 := by
    rw [labelSupport,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    change ((e (parentWord A u (ι j).val)).1 ≠ 0 ∨ (e (parentWord A u (ι j).val)).2 ≠ 0) ↔ _
    constructor
    · rintro (h|h) hz <;> simp [hz] at h
    · intro h
      by_contra! hn
      exact h (e.injective (by rw [e.map_zero]; exact Prod.ext hn.1 hn.2))
  apply Finset.card_equiv ι
  intro j
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hl j

theorem retained_word_support_card (D : Finset J) (A : Matrix J J E) (u : J → E) :
    (Finset.univ.filter (fun i : ↥(surviving D) => parentWord A u i.val ≠ 0)).card =
      (Finset.univ.filter (fun i : J => i ∉ D ∧ u i ≠ 0)).card +
      (Finset.univ.filter (fun j : J => (u ᵥ* A) j ≠ 0)).card := by
  let L := {i : J // i ∉ D ∧ u i ≠ 0}
  let R := {j : J // (u ᵥ* A) j ≠ 0}
  let T := {i : ↥(surviving D) // parentWord A u i.val ≠ 0}
  let e : T ≃ L ⊕ R := {
    toFun := fun t =>
      match h : t.val.val with
      | .inl i => .inl ⟨i,(mem_surviving_left D i).mp (h ▸ t.val.property),by
          have hz := t.property; rw [h] at hz; exact hz⟩
      | .inr i => .inr ⟨i,by have hz := t.property; rw [h] at hz; exact hz⟩
    invFun := Sum.elim
      (fun i => ⟨⟨.inl i.val,(mem_surviving_left D i.val).mpr i.property.1⟩,i.property.2⟩)
      (fun j => ⟨⟨.inr j.val,mem_surviving_right D j.val⟩,j.property⟩)
    left_inv := by
      rintro ⟨⟨i,hi⟩,h⟩
      cases i <;> rfl
    right_inv := by
      rintro (i | j) <;> rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum] at hc
  simp only [T,L,R,Fintype.card_subtype] at hc
  exact hc

theorem retained_code_ame {n q : ℕ} (hq : 0 < q) (alphabet : Fin q ≃ K) (P : FieldPhase K)
    (h2 : (2:K) ≠ 0) (σ : E ≃+* E) (A : Matrix J J E)
    (hA : A * (A.map σ).transpose = -1) (e : E ≃+ K × K) (φ : E →+ K)
    (hφ : ∀ x y : E, φ (x*σ y) = (e y).2*(e x).1 - (e x).2*(e y).1)
    (Dp Dm : Finset J) (hD : Disjoint Dp Dm) (ι : Fin n ≃ ↥(surviving (Dp ∪ Dm)))
    (hDist : ∀ u : ParentInputs e Dp Dm, u ≠ 0 →
      n/2 < (Finset.univ.filter (fun i : J => i ∉ (Dp ∪ Dm) ∧ u.val i ≠ 0)).card +
        (Finset.univ.filter (fun j : J => (u.val ᵥ* A) j ≠ 0)).card) :
    ∃ v : Config n q → ℂ, AME v := by
  let T := ParentInputs e Dp Dm
  let f := retainedLabels e Dp Dm ι A
  let C := T.map f
  letI : Fintype C := Fintype.ofFinite _
  have hCard : Fintype.card C = Fintype.card (Fin n → K) := by
    let eC : T ≃ C := Equiv.ofBijective (fun u : T => ⟨f u.val,⟨u.val,u.property,rfl⟩⟩) (by
      constructor
      · intro u v huv
        exact Subtype.ext (retained_right_injective σ A hA e Dp Dm ι (congrArg Subtype.val huv))
      · rintro ⟨c,u,hu,rfl⟩
        exact ⟨⟨u,hu⟩,rfl⟩)
    rw [← Nat.card_eq_fintype_card,Nat.card_congr eC.symm,
      card_constrainedInputs e Dp Dm hD,Fintype.card_fun,Fintype.card_fin]
    congr 1
    have hn := Fintype.card_congr ι
    rw [Fintype.card_fin,Fintype.card_coe,surviving_card,Finset.card_union_of_disjoint hD] at hn
    omega
  refine ame_of_isotropic_code P C h2 (retained_isotropic σ A hA e φ hφ Dp Dm ι) hCard
    hq alphabet ?_
  intro c hc
  obtain ⟨u,hu,hc'⟩ := c.property
  have hu0 : (⟨u,hu⟩ : T) ≠ 0 := by
    intro hz
    apply hc
    apply Subtype.ext
    have he : u = 0 := congrArg Subtype.val hz
    rw [← hc',he,map_zero]
    rfl
  rw [← hc',retained_site_support,retained_word_support_card]
  exact hDist ⟨u,hu⟩ hu0

#print axioms retained_isotropic
#print axioms retained_right_injective
#print axioms retained_site_support
#print axioms retained_code_ame
end
end Vienna35.LongOddMother
