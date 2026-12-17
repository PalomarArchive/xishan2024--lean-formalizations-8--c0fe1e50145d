module
public import Vienna35.PureCutCertificate
public import Vienna35.FifteenCutMasks

@[expose] public section
namespace Vienna35.Fifteen
open Matrix
open scoped Matrix BigOperators Classical

def physicalCut {F : Type*} (g : GraphInput) (decode : Nat → F)
    (S : Finset (Fin 15)) :
    Matrix {i : Fin 15 // i ∉ S} ↥S F :=
  graphCutMatrix (fun i j => decode (graphCoeff g i j)) Subtype.val Subtype.val

theorem maskCut_eq_cutWord (S : Finset (Fin 15)) :
    maskCut (cutMask S) = PureCuts.cutWord S := by
  unfold maskCut PureCuts.cutWord
  apply List.filter_congr
  intro i _
  exact Bool.eq_iff_iff.mpr (by simpa using cutMask_bit S i)

theorem graphCut_physical_injective {F : Type*} [Field F] {g : GraphInput} {decode : Nat → F}
    {S : Finset (Fin 15)} (hS : S.card = 7)
    (h : Function.Injective (graphCut g decode (maskCut (cutMask S))).mulVec) :
    Function.Injective (physicalCut g decode S).mulVec := by
  let eA : Fin 7 ≃ ↥S := PureCuts.idxCut S hS
  have hB : Sᶜ.card = 8 := by rw [Finset.card_compl]; simp [hS]
  let eB : Fin 8 ≃ {i : Fin 15 // i ∉ S} :=
    (PureCuts.idxCut Sᶜ hB).trans (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)
  have heA (j : Fin 7) : (eA j).val = kept (maskCut (cutMask S)) j := by
    rw [maskCut_eq_cutWord]
    exact PureCuts.idxCut_val S hS j
  have heB (i : Fin 8) : (eB i).val = traced (maskCut (cutMask S)) i := by
    rw [maskCut_eq_cutWord]
    change (PureCuts.idxCut _ hB i).val = PureCuts.codeIndex (PureCuts.complementWord (PureCuts.cutWord S)) i
    rw [PureCuts.complementWord_cutWord]
    exact PureCuts.idxCut_val _ hB i
  have hm (x : ↥S → F) (i : Fin 8) :
      (graphCut g decode (maskCut (cutMask S)) *ᵥ (x ∘ eA)) i =
        (physicalCut g decode S *ᵥ x) (eB i) := by
    simp only [Matrix.mulVec,dotProduct,physicalCut,graphCutMatrix]
    rw [← Equiv.sum_comp eA]
    apply Finset.sum_congr rfl
    intro j _
    simp [graphCut,heA,heB, Function.comp_apply]
  intro x y hx
  have he : x ∘ eA = y ∘ eA := h (funext fun i => by rw [hm, hm, hx])
  funext j
  simpa [Function.comp_apply] using congrFun he (eA.symm j)

def rotation (a : Fin 15) : Fin 15 ≃ Fin 15 := Equiv.addRight a

theorem graphCoeff_rotate (g : GraphInput) (a i j : Fin 15) :
    graphCoeff g (rotation a i) (rotation a j) = graphCoeff g i j := by
  have he : (((j.val+a.val)%15)+15-((i.val+a.val)%15))%15 =
      (j.val+15-i.val)%15 := by omega
  simpa [graphCoeff,rotation,Fin.val_add] using congrArg (fun k => g.graph[k]?.getD 0) he

def rotatedCut (a : Fin 15) (S : Finset (Fin 15)) := S.map (rotation a).toEmbedding

theorem mem_rotatedCut {S : Finset (Fin 15)} {a i : Fin 15} :
    rotation a i ∈ rotatedCut a S ↔ i ∈ S := by simp [rotatedCut]

theorem physicalCut_injective_of_rotated {F : Type*} [Field F]
    {g : GraphInput} {decode : Nat → F} (a : Fin 15) (S : Finset (Fin 15))
    (h : Function.Injective (physicalCut g decode (rotatedCut a S)).mulVec) :
    Function.Injective (physicalCut g decode S).mulVec := by
  let eA : ↥S ≃ ↥(rotatedCut a S) := Equiv.subtypeEquiv (rotation a) (fun _ => mem_rotatedCut.symm)
  let eB : {i : Fin 15 // i ∉ S} ≃ {i : Fin 15 // i ∉ rotatedCut a S} :=
    Equiv.subtypeEquiv (rotation a) (fun _ => not_congr mem_rotatedCut.symm)
  have hm (x : ↥S → F) (i : {i : Fin 15 // i ∉ S}) :
      (physicalCut g decode (rotatedCut a S) *ᵥ (x ∘ eA.symm)) (eB i) =
        (physicalCut g decode S *ᵥ x) i := by
    simp only [Matrix.mulVec,dotProduct]
    rw [← Equiv.sum_comp eA]
    apply Finset.sum_congr rfl
    intro j _
    have hG : graphCoeff g (eB i).val (eA j).val = graphCoeff g i.val j.val :=
      graphCoeff_rotate g a _ _
    simp [physicalCut,graphCutMatrix,hG, Function.comp_apply]
  intro x y hx
  have hh : x ∘ eA.symm = y ∘ eA.symm := h (funext fun i => by
    rw [show i = eB (eB.symm i) by simp,hm,hm,hx])
  funext j
  simpa [Function.comp_apply] using congrFun hh (eA j)

#print axioms Vienna35.Fifteen.physicalCut_injective_of_rotated
end Vienna35.Fifteen
