module
public import Vienna35.ThirteenGraphState

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical
open Matrix

def alphabet6 : Fin 6 ≃ ZMod 2 × ZMod 3 :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod,ZMod.card])).symm

def alphabet12 : Fin 12 ≃ (Fin 2 → ZMod 2) × ZMod 3 :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod,Fintype.card_fun,ZMod.card])).symm

def flattenPair {n : ℕ} {X : Type} : (Fin n → Fin 2 → X) ≃ (Fin (2*n) → X) where
  toFun f i := f (splitPair i).1 (splitPair i).2
  invFun f i j := f ((splitPair (n := n)).symm (i,j))
  left_inv f := by funext i j; simp
  right_inv f := by funext i; exact congrArg f ((splitPair (n := n)).symm_apply_apply i)

def siteChart {K I X Y : Type} {d : ℕ} (a : Fin d ≃ X × Y) (e : K ≃ I) :
    (I → Fin d) ≃ (K → X) × (K → Y) where
  toFun f := (fun i => (a (f (e i))).1, fun i => (a (f (e i))).2)
  invFun x i := a.symm (x.1 (e.symm i), x.2 (e.symm i))
  left_inv f := by funext i; simp
  right_inv x := by apply Prod.ext <;> funext i <;> simp

def retainedChart6 (S : Finset (Fin 13)) (h : S.card = 6) :
    LocalConfig 6 S ≃ (Fin 6 → ZMod 2) × (Fin 6 → ZMod 3) :=
  siteChart alphabet6 (indexCut S h)

def traceIndex (S : Finset (Fin 13)) (h : S.card = 6) :
    Fin 7 ≃ {i : Fin 13 // i ∉ S} :=
  (indexCut Sᶜ (by simp [Finset.card_compl,h])).trans
    (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)

def tracedChart6 (S : Finset (Fin 13)) (h : S.card = 6) :
    ComplementConfig 6 S ≃ (Fin 7 → ZMod 2) × (Fin 7 → ZMod 3) :=
  siteChart alphabet6 (traceIndex S h)

def retainedChart12 (S : Finset (Fin 13)) (h : S.card = 6) :
    LocalConfig 12 S ≃ (Fin 12 → ZMod 2) × (Fin 6 → ZMod 3) :=
  (siteChart alphabet12 (indexCut S h)).trans (Equiv.prodCongr flattenPair (Equiv.refl _))

def tracedChart12 (S : Finset (Fin 13)) (h : S.card = 6) :
    ComplementConfig 12 S ≃ (Fin 14 → ZMod 2) × (Fin 7 → ZMod 3) :=
  (siteChart alphabet12 (traceIndex S h)).trans (Equiv.prodCongr flattenPair (Equiv.refl _))

/-- Reindex the actual physical partial trace, not a replacement of its
traced register by an unrelated sum. -/
theorem cutCross_chart {X Y : Type} {d : ℕ} [Fintype Y]
    (S : Finset (Fin 13)) (R : LocalConfig d S ≃ X) (T : ComplementConfig d S ≃ Y)
    (u : Config 13 d → ℂ) (v : X × Y → ℂ)
    (he : ∀ x y, u ((cutEquiv S).symm (x,y)) = v (R x,T y))
    (x x' : LocalConfig d S) :
    cutCross u u S x x' = crossReduction v v (R x) (R x') := by
  unfold cutCross crossReduction
  simp_rw [Function.comp_apply,he]
  exact Equiv.sum_comp T (fun y => v (R x,y) * star (v (R x',y)))

end
end Vienna35.Thirteen
