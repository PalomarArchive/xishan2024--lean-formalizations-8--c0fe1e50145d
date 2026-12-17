module
public import Vienna35.ThirteenBranchSplit

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical
open Matrix

theorem cutJoin_retained {d : ℕ} (S : Finset (Fin 13)) (h : S.card = 6)
    (x : LocalConfig d S) (y : ComplementConfig d S) (i : Fin 6) :
    (cutEquiv S).symm (x,y) (retained (cutList S) i) = x (indexCut S h i) := by
  rw [← indexCut_retained S h i]
  exact congrFun (congrArg Prod.fst ((cutEquiv S).apply_symm_apply (x,y))) _

theorem cutJoin_traced {d : ℕ} (S : Finset (Fin 13)) (h : S.card = 6)
    (x : LocalConfig d S) (y : ComplementConfig d S) (i : Fin 7) :
    (cutEquiv S).symm (x,y) (traced (cutList S) i) = y (traceIndex S h i) := by
  have he := indexCut_traced S h i
  change (traceIndex S h i).val = _ at he
  rw [← he]
  exact congrFun (congrArg Prod.snd ((cutEquiv S).apply_symm_apply (x,y))) _

def mixture6B (A : List (Fin 13)) :=
  singleCutState 2 A binaryGraph binaryLabels (fun j : Fin 144 => (label6 j).1)
def mixture6T (A : List (Fin 13)) :=
  singleCutState 3 A ternaryGraph ternaryLabels (fun j : Fin 144 => (label6 j).2)
def mixture12B (A : List (Fin 13)) :=
  pairCutState A (fun j : Fin 36 => (label12 j).1)
def mixture12T (A : List (Fin 13)) :=
  singleCutState 3 A ternaryGraph ternaryLabels (fun j : Fin 36 => (label12 j).2)

theorem mixture6_split_branch (S : Finset (Fin 13)) (h : S.card = 6)
    (j : Fin 144) (x : LocalConfig 6 S) (y : ComplementConfig 6 S) :
    physicalBranch6 (label6 j) ((cutEquiv S).symm (x,y)) =
      graphTensorLocal ((mixture6B (cutList S)).state j) ((mixture6T (cutList S)).state j)
        (retainedChart6 S h x,tracedChart6 S h y) := by
  rw [physicalBranch6,singleGraph_split 2 S h binaryGraph binaryLabels binaryGraph_symmetric
      (fun j => (label6 j).1) j,singleGraph_split 3 S h ternaryGraph ternaryLabels ternaryGraph_symmetric
      (fun j => (label6 j).2) j]
  unfold graphTensorLocal
  apply congrArg₂ (· * ·) <;> apply congrArg <;> apply Prod.ext <;> funext i <;>
    simp only [Function.comp_apply,cutJoin_retained S h,cutJoin_traced S h] <;> rfl

theorem mixture12_split_branch (S : Finset (Fin 13)) (h : S.card = 6)
    (j : Fin 36) (x : LocalConfig 12 S) (y : ComplementConfig 12 S) :
    physicalBranch12 (label12 j) ((cutEquiv S).symm (x,y)) =
      graphTensorLocal ((mixture12B (cutList S)).state j) ((mixture12T (cutList S)).state j)
        (retainedChart12 S h x,tracedChart12 S h y) := by
  rw [physicalBranch12,pairGraph_split S h (fun j => (label12 j).1) j,
    singleGraph_split 3 S h ternaryGraph ternaryLabels ternaryGraph_symmetric (fun j => (label12 j).2) j]
  unfold graphTensorLocal
  apply congrArg₂ (· * ·)
  · apply congrArg
    apply Prod.ext
    · funext i
      change ((alphabet12 ((cutEquiv S).symm (x,y) (splitPair (n := 13) (pairPhysicalCut S h (.inl i))).1)).1
          (splitPair (n := 13) (pairPhysicalCut S h (.inl i))).2) = _
      rw [pairPhysicalCut_inl,cutJoin_retained S h]
      rfl
    · funext i
      change ((alphabet12 ((cutEquiv S).symm (x,y) (splitPair (n := 13) (pairPhysicalCut S h (.inr i))).1)).1
          (splitPair (n := 13) (pairPhysicalCut S h (.inr i))).2) = _
      rw [pairPhysicalCut_inr,cutJoin_traced S h]
      rfl
  · apply congrArg
    apply Prod.ext <;> funext i <;>
      simp [Function.comp_apply,cutJoin_retained S h,cutJoin_traced S h,
        retainedChart12,tracedChart12,siteChart]

theorem mixture6_physical_cut (S : Finset (Fin 13)) (h : S.card = 6)
    (j : Fin 144) (x x' : LocalConfig 6 S) :
    cutCross (physicalBranch6 (label6 j)) (physicalBranch6 (label6 j)) S x x' =
      crossReduction (graphTensorLocal ((mixture6B (cutList S)).state j) ((mixture6T (cutList S)).state j))
        (graphTensorLocal ((mixture6B (cutList S)).state j) ((mixture6T (cutList S)).state j))
        (retainedChart6 S h x) (retainedChart6 S h x') :=
  cutCross_chart S (retainedChart6 S h) (tracedChart6 S h) _ _ (mixture6_split_branch S h j) _ _

theorem mixture12_physical_cut (S : Finset (Fin 13)) (h : S.card = 6)
    (j : Fin 36) (x x' : LocalConfig 12 S) :
    cutCross (physicalBranch12 (label12 j)) (physicalBranch12 (label12 j)) S x x' =
      crossReduction (graphTensorLocal ((mixture12B (cutList S)).state j) ((mixture12T (cutList S)).state j))
        (graphTensorLocal ((mixture12B (cutList S)).state j) ((mixture12T (cutList S)).state j))
        (retainedChart12 S h x) (retainedChart12 S h x') :=
  cutCross_chart S (retainedChart12 S h) (tracedChart12 S h) _ _ (mixture12_split_branch S h j) _ _

#print axioms mixture6_physical_cut
#print axioms mixture12_physical_cut
end
end Vienna35.Thirteen
