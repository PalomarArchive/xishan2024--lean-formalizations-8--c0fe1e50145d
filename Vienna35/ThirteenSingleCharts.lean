module
public import Vienna35.ThirteenPhysicalReduction
public import Vienna35.ThirteenMarginalCancel

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical
open Matrix

def oneAlphabet (q : ℕ) [NeZero q] : Fin q ≃ ZMod q :=
  (Fintype.equivFinOfCardEq (ZMod.card q)).symm

def pairAlphabet : Fin 4 ≃ (Fin 2 → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_fun,ZMod.card])).symm

def singlePhysicalGraph (q : ℕ) [Fact q.Prime] {r : ℕ}
    (G : Fin 13 → Fin 13 → ZMod q) (L : Fin r → Fin 13 → ZMod q) (j : ℕ)
    (x : Config 13 q) : ℂ :=
  singleGraph q G L j (oneAlphabet q ∘ x)

def doublePhysicalGraph (j : ℕ) (x : Config 13 4) : ℂ :=
  pairGraph j (flattenPair (pairAlphabet ∘ x))

def indexedChart {I K X Y : Type} (a : X ≃ Y) (e : K ≃ I) : (I → X) ≃ (K → Y) where
  toFun f := a ∘ f ∘ e
  invFun g := a.symm ∘ g ∘ e.symm
  left_inv f := by funext i; simp
  right_inv g := by funext i; simp

def graphXChart (q : ℕ) [NeZero q] (S : Finset (Fin 13)) (h : S.card = 6) :
    LocalConfig q S ≃ (Fin 6 → ZMod q) :=
  indexedChart (oneAlphabet q) (indexCut S h)

def graphYChart (q : ℕ) [NeZero q] (S : Finset (Fin 13)) (h : S.card = 6) :
    ComplementConfig q S ≃ (Fin 7 → ZMod q) :=
  indexedChart (oneAlphabet q) (traceIndex S h)

def graphPairXChart (S : Finset (Fin 13)) (h : S.card = 6) :
    LocalConfig 4 S ≃ (Fin 12 → ZMod 2) :=
  (indexedChart pairAlphabet (indexCut S h)).trans flattenPair

def graphPairYChart (S : Finset (Fin 13)) (h : S.card = 6) :
    ComplementConfig 4 S ≃ (Fin 14 → ZMod 2) :=
  (indexedChart pairAlphabet (traceIndex S h)).trans flattenPair

theorem singleGraph_branch_cut (q : ℕ) [Fact q.Prime] {r : ℕ} {J : Type}
    (G : Fin 13 → Fin 13 → ZMod q) (L : Fin r → Fin 13 → ZMod q)
    (hG : ∀ i j, G i j = G j i) (lab : J → ℕ)
    (S : Finset (Fin 13)) (h : S.card = 6) (j : J) (x y : LocalConfig q S) :
    cutCross (singlePhysicalGraph q G L (lab j)) (singlePhysicalGraph q G L (lab j)) S x y =
      crossReduction ((singleCutState q (cutList S) G L lab).state j)
        ((singleCutState q (cutList S) G L lab).state j) (graphXChart q S h x) (graphXChart q S h y) := by
  apply cutCross_chart S (graphXChart q S h) (graphYChart q S h)
  intro x z
  rw [singlePhysicalGraph,singleGraph_split q S h G L hG lab j]
  apply congrArg
  apply Prod.ext <;> funext i <;>
    simp only [Function.comp_apply,cutJoin_retained S h,cutJoin_traced S h] <;> rfl

theorem pairGraph_branch_cut {J : Type} (lab : J → ℕ)
    (S : Finset (Fin 13)) (h : S.card = 6) (j : J) (x y : LocalConfig 4 S) :
    cutCross (doublePhysicalGraph (lab j)) (doublePhysicalGraph (lab j)) S x y =
      crossReduction ((pairCutState (cutList S) lab).state j)
        ((pairCutState (cutList S) lab).state j) (graphPairXChart S h x) (graphPairXChart S h y) := by
  apply cutCross_chart S (graphPairXChart S h) (graphPairYChart S h)
  intro x z
  rw [doublePhysicalGraph,pairGraph_split S h lab j]
  apply congrArg
  apply Prod.ext
  · funext i
    change (pairAlphabet ((cutEquiv S).symm (x,z) (splitPair (n := 13) (pairPhysicalCut S h (.inl i))).1))
      (splitPair (n := 13) (pairPhysicalCut S h (.inl i))).2 = _
    rw [pairPhysicalCut_inl,cutJoin_retained S h]
    rfl
  · funext i
    change (pairAlphabet ((cutEquiv S).symm (x,z) (splitPair (n := 13) (pairPhysicalCut S h (.inr i))).1))
      (splitPair (n := 13) (pairPhysicalCut S h (.inr i))).2 = _
    rw [pairPhysicalCut_inr,cutJoin_traced S h]
    rfl

end
end Vienna35.Thirteen
