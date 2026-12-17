module
public import Vienna35.GeneralOddGraphCompression
public import Vienna35.GeneralOddProductReduction
public import Vienna35.RepeatedBranchCompression

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
open Matrix

variable {I : Type} [Fintype I] {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
variable {n a : ℕ}

def graphSiteChart {X : Type} (e : Fin a ≃ ∀ i,F i) : (X → Fin a) ≃ (∀ i, X → F i) where
  toFun x i s := e (x s) i
  invFun x s := e.symm (fun i => x i s)
  left_inv x := by funext s; exact e.symm_apply_apply (x s)
  right_inv x := by funext i s; exact congrFun (e.apply_symm_apply (fun i => x i s)) i

/-- Product of graph phases in physical site order, grouped into the same
finite product alphabet at each site. It is deliberately unnormalized;
the final square-root coefficient incorporates the common normalization. -/
def graphPhysicalProduct (e : Fin a ≃ ∀ i,F i)
    (P : ∀ i, FieldPhase (F i)) (G : ∀ i, Fin n → Fin n → F i)
    (z : GraphLabels n F) (x : Config n a) : ℂ :=
  ∏ i, graphPhysicalVector (P i) 1 (G i) (z i) (fun s => e (x s) i)

def graphBalancedMatrix (G : ∀ i, Fin n → Fin n → F i)
    (S : GraphBalancedCut n) (i : I) :
    Matrix {j : Fin n // j ∉ S.val} ↥S.val (F i) :=
  graphCutMatrix (G i) Subtype.val Subtype.val

def graphBalancedState {J : Type} (P : ∀ i, FieldPhase (F i)) (G : ∀ i, Fin n → Fin n → F i)
    (z : J → GraphLabels n F) (S : GraphBalancedCut n) (i : I) :
    GraphCutState (F i) ↥S.val {j : Fin n // j ∉ S.val} J where
  phase := P i
  norm := 1
  qa := graphQuadraticAlong (G i) Subtype.val
  qb := graphQuadraticAlong (G i) Subtype.val
  cut := graphBalancedMatrix G S i
  za j t := z j i t.val
  zb j t := z j i t.val

theorem graphPhysicalProduct_split {J : Type} (e : Fin a ≃ ∀ i,F i)
    (P : ∀ i, FieldPhase (F i)) (G : ∀ i, Fin n → Fin n → F i)
    (hG : ∀ i s t, G i s t = G i t s) (z : J → GraphLabels n F) (j : J)
    (S : GraphBalancedCut n) (x : LocalConfig a S.val) (y : ComplementConfig a S.val) :
    graphPhysicalProduct e P G (z j) ((cutEquiv S.val).symm (x,y)) =
      ∏ i, (graphBalancedState P G z S i).state j
        ((graphSiteChart e x) i,(graphSiteChart e y) i) := by
  apply Finset.prod_congr rfl
  intro i _
  change graphPhysicalVector (P i) 1 (G i) (z j i)
    (fun s => e ((cutEquiv S.val).symm (x,y) s) i) = _
  let E := Equiv.sumCompl (p := fun s : Fin n => s ∈ S.val)
  have hA : E ∘ Sum.inl = (Subtype.val : ↥S.val → Fin n) := rfl
  have hB : E ∘ Sum.inr = (Subtype.val : {s : Fin n // s ∉ S.val} → Fin n) := rfl
  rw [graphPhysicalVector_split (P i) 1 (G i) (hG i) E,hA,hB]
  have hX : (fun s => e ((cutEquiv S.val).symm (x,y) s) i) ∘ Subtype.val =
      (graphSiteChart e x) i := by
    funext s
    exact congrArg (fun t => e t i)
      (congrFun (congrArg Prod.fst ((cutEquiv S.val).apply_symm_apply (x,y))) s)
  have hY : (fun s => e ((cutEquiv S.val).symm (x,y) s) i) ∘ Subtype.val =
      (graphSiteChart e y) i := by
    funext s
    exact congrArg (fun t => e t i)
      (congrFun (congrArg Prod.snd ((cutEquiv S.val).apply_symm_apply (x,y))) s)
  rw [hX,hY]
  rfl

theorem graphPhysicalProduct_cross {J : Type} (e : Fin a ≃ ∀ i,F i)
    (P : ∀ i, FieldPhase (F i)) (G : ∀ i, Fin n → Fin n → F i)
    (hG : ∀ i s t, G i s t = G i t s) (z : J → GraphLabels n F) (j : J)
    (S : GraphBalancedCut n) (x y : LocalConfig a S.val) :
    cutCross (graphPhysicalProduct e P G (z j)) (graphPhysicalProduct e P G (z j)) S.val x y =
      ∏ i, crossReduction ((graphBalancedState P G z S i).state j)
        ((graphBalancedState P G z S i).state j)
        ((graphSiteChart e x) i) ((graphSiteChart e y) i) := by
  rw [cutCross, crossReduction]
  simp only [Function.comp_apply, graphPhysicalProduct_split e P G hG z j S]
  rw [← Equiv.sum_comp (graphSiteChart e).symm]
  simp only [Equiv.apply_symm_apply]
  exact crossReduction_pi_prod _ _ _

#print axioms graphPhysicalProduct_split
#print axioms graphPhysicalProduct_cross
end
end Vienna35
