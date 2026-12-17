module
public import Vienna35.LongOddMotherProjector
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace Vienna35.LongOddMother
open Matrix
open scoped BigOperators Classical

variable {F I J : Type*} [Field F]

def reindexLabels (r : J → I) : WeylLabels I F →+ WeylLabels J F where
  toFun v := (v.1 ∘ r,v.2 ∘ r)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem deletedLines_preserve_isotropic [Fintype I] (S : Finset I) (C : CodeGroup I F)
    (hC : Isotropic C)
    (hzero : ∀ c d : C, ∀ i ∉ S, d.val.2 i * c.val.1 i = c.val.2 i * d.val.1 i) :
    Isotropic (C.map (reindexLabels (fun i : ↥S => i.val))) := by
  intro c d
  obtain ⟨u,hu,huc⟩ := c.property
  obtain ⟨v,hv,hvd⟩ := d.property
  let cu : C := ⟨u,hu⟩
  let cv : C := ⟨v,hv⟩
  have h := hC cu cv
  have hk : (∑ i ∈ S, cv.val.2 i * cu.val.1 i) = (∑ i ∈ S, cu.val.2 i * cv.val.1 i) := by
    let f := fun i => cv.val.2 i * cu.val.1 i
    let g := fun i => cu.val.2 i * cv.val.1 i
    change ∑ i ∈ S, f i = ∑ i ∈ S, g i
    change ∑ i : I, f i = ∑ i : I, g i at h
    rw [← Finset.sum_add_sum_compl S f,← Finset.sum_add_sum_compl S g] at h
    have ht : (∑ i ∈ Sᶜ, f i) = ∑ i ∈ Sᶜ, g i := by
      apply Finset.sum_congr rfl
      exact fun i hi => hzero cu cv i (Finset.mem_compl.mp hi)
    exact add_right_cancel (ht ▸ h)
  change dotProduct d.val.2 c.val.1 = dotProduct c.val.2 d.val.1
  rw [← huc,← hvd]
  simp only [reindexLabels,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dotProduct,Function.comp_apply]
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => v.2 i * u.1 i)).symm.trans
    (hk.trans (Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => u.2 i * v.1 i)))

theorem reindexLabels_map_card (C : CodeGroup I F) [Fintype C] (r : J → I)
    [Fintype ↥(C.map (reindexLabels r))]
    (hinj : Function.Injective (fun c : C => reindexLabels r c.val)) :
    Fintype.card ↥(C.map (reindexLabels r)) = Fintype.card C := by
  let f : C → ↥(C.map (reindexLabels r)) :=
    fun c => ⟨reindexLabels r c.val,⟨c.val,c.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h),?_⟩
    intro d
    obtain ⟨c,hc,hd⟩ := d.property
    exact ⟨⟨c,hc⟩,Subtype.ext hd⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem fixedLine_symplectic_zero (r : F × F) (a b : F) :
    (b*r.2)*(a*r.1) = (a*r.2)*(b*r.1) := by ring

#print axioms deletedLines_preserve_isotropic
#print axioms reindexLabels_map_card
end Vienna35.LongOddMother
