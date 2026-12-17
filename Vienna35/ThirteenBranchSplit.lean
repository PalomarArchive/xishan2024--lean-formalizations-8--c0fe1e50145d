module
public import Vienna35.ThirteenGraphChart

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical
open Matrix

def singleGraph (q : ℕ) [Fact q.Prime] {r : ℕ}
    (G : Fin 13 → Fin 13 → ZMod q) (L : Fin r → Fin 13 → ZMod q) (k : ℕ) :
    (Fin 13 → ZMod q) → ℂ :=
  graphPhysicalVector (primePhase q) (graphNormal q 13) G (graphLabel L (digits q r k))

def pairGraph (k : ℕ) : (Fin 26 → ZMod 2) → ℂ :=
  graphPhysicalVector (primePhase 2) (graphNormal 2 26) pairGraphFlat (graphLabel pairLabelsFlat (digits 2 2 k))

def physicalBranch6 (l : ℕ × ℕ) (x : Config 13 6) : ℂ :=
  singleGraph 2 binaryGraph binaryLabels l.1 (fun i => (alphabet6 (x i)).1) *
  singleGraph 3 ternaryGraph ternaryLabels l.2 (fun i => (alphabet6 (x i)).2)

def physicalBranch12 (l : ℕ × ℕ) (x : Config 13 12) : ℂ :=
  pairGraph l.1 (flattenPair (fun i => (alphabet12 (x i)).1)) *
  singleGraph 3 ternaryGraph ternaryLabels l.2 (fun i => (alphabet12 (x i)).2)

def singleCutState (q : ℕ) [Fact q.Prime] {r : ℕ} {J : Type}
    (A : List (Fin 13)) (G : Fin 13 → Fin 13 → ZMod q) (L : Fin r → Fin 13 → ZMod q)
    (lab : J → ℕ) : GraphCutState (ZMod q) (Fin 6) (Fin 7) J where
  phase := primePhase q
  norm := graphNormal q 13
  qa := graphQuadraticAlong G (retained A)
  qb := graphQuadraticAlong G (traced A)
  cut := singleCut A G
  za j := (graphLabel L (digits q r (lab j))) ∘ retained A
  zb j := (graphLabel L (digits q r (lab j))) ∘ traced A

def pairCutState {J : Type} (A : List (Fin 13)) (lab : J → ℕ) :
    GraphCutState (ZMod 2) (Fin 12) (Fin 14) J where
  phase := primePhase 2
  norm := graphNormal 2 26
  qa := graphQuadraticAlong pairGraphFlat (fun i =>
    splitPair.symm (retained A (splitPair (n := 6) i).1,(splitPair (n := 6) i).2))
  qb := graphQuadraticAlong pairGraphFlat (fun i =>
    splitPair.symm (traced A (splitPair (n := 7) i).1,(splitPair (n := 7) i).2))
  cut := pairCut A
  za j i := graphLabel binaryPairLabels (digits 2 2 (lab j))
    (retained A (splitPair (n := 6) i).1,(splitPair (n := 6) i).2)
  zb j i := graphLabel binaryPairLabels (digits 2 2 (lab j))
    (traced A (splitPair (n := 7) i).1,(splitPair (n := 7) i).2)

theorem singleGraph_split (q : ℕ) [Fact q.Prime] {r : ℕ} {J : Type}
    (S : Finset (Fin 13)) (h : S.card = 6)
    (G : Fin 13 → Fin 13 → ZMod q) (L : Fin r → Fin 13 → ZMod q)
    (hG : ∀ i j, G i j = G j i) (lab : J → ℕ) (j : J) (x : Fin 13 → ZMod q) :
    singleGraph q G L (lab j) x =
      (singleCutState q (cutList S) G L lab).state j
        (x ∘ retained (cutList S), x ∘ traced (cutList S)) := by
  rw [singleGraph,graphPhysicalVector_split _ _ G hG (physicalCut S h)]
  have ha : physicalCut S h ∘ Sum.inl = retained (cutList S) := funext (physicalCut_inl S h)
  have hb : physicalCut S h ∘ Sum.inr = traced (cutList S) := funext (physicalCut_inr S h)
  rw [ha,hb]
  rfl

theorem pairGraph_split {J : Type} (S : Finset (Fin 13)) (h : S.card = 6)
    (lab : J → ℕ) (j : J) (x : Fin 26 → ZMod 2) :
    pairGraph (lab j) x =
      (pairCutState (cutList S) lab).state j
        (x ∘ pairPhysicalCut S h ∘ Sum.inl, x ∘ pairPhysicalCut S h ∘ Sum.inr) := by
  rw [pairGraph,graphPhysicalVector_split _ _ pairGraphFlat
    (fun i j => binaryPairGraph_symmetric (splitPair i) (splitPair j)) (pairPhysicalCut S h)]
  have ha (i : Fin 12) : pairPhysicalCut S h (.inl i) =
      splitPair.symm (retained (cutList S) (splitPair (n := 6) i).1,(splitPair (n := 6) i).2) := by
    apply (splitPair (n := 13)).injective
    rw [pairPhysicalCut_inl,Equiv.apply_symm_apply]
  have hb (i : Fin 14) : pairPhysicalCut S h (.inr i) =
      splitPair.symm (traced (cutList S) (splitPair (n := 7) i).1,(splitPair (n := 7) i).2) := by
    apply (splitPair (n := 13)).injective
    rw [pairPhysicalCut_inr,Equiv.apply_symm_apply]
  have hg : graphCutMatrix pairGraphFlat (pairPhysicalCut S h ∘ Sum.inl)
      (pairPhysicalCut S h ∘ Sum.inr) = pairCut (cutList S) := by
    ext i j
    simp only [graphCutMatrix,Matrix.of_apply,pairGraphFlat,Function.comp_apply,
      pairPhysicalCut_inl,pairPhysicalCut_inr]
    rfl
  have hzA : graphLabel pairLabelsFlat (digits 2 2 (lab j)) ∘ pairPhysicalCut S h ∘ Sum.inl =
      (pairCutState (cutList S) lab).za j := by
    funext i
    change graphLabel binaryPairLabels (digits 2 2 (lab j)) (splitPair (pairPhysicalCut S h (.inl i))) = _
    rw [pairPhysicalCut_inl]
    rfl
  have hzB : graphLabel pairLabelsFlat (digits 2 2 (lab j)) ∘ pairPhysicalCut S h ∘ Sum.inr =
      (pairCutState (cutList S) lab).zb j := by
    funext i
    change graphLabel binaryPairLabels (digits 2 2 (lab j)) (splitPair (pairPhysicalCut S h (.inr i))) = _
    rw [pairPhysicalCut_inr]
    rfl
  rw [GraphCutState.state,hg,← hzA,← hzB]
  have ha' : pairPhysicalCut S h ∘ Sum.inl = _ := funext ha
  have hb' : pairPhysicalCut S h ∘ Sum.inr = _ := funext hb
  simp only [pairCutState,ha',hb']

end
end Vienna35.Thirteen
