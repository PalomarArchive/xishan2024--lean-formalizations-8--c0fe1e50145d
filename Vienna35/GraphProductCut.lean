module
public import Vienna35.GraphPhysicalSplit
public import Vienna35.GraphResponseCertificate
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
open Matrix

structure GraphCutState (F A B J : Type) [Field F] [Fintype F] where
  phase : FieldPhase F
  norm : ℂ
  qa : (A → F) → F
  qb : (B → F) → F
  cut : Matrix B A F
  za : J → A → F
  zb : J → B → F

variable {F E A B A' B' J : Type} [Field F] [Fintype F] [Field E] [Fintype E]
variable [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype J]

def GraphCutState.state (D : GraphCutState F A B J) (j : J) :
    (A → F) × (B → F) → ℂ :=
  splitGraphVector D.phase D.norm (fun a => D.qa a + dotProduct (D.za j) a)
    D.qb (fun a => D.cut *ᵥ a) (D.zb j)

def GraphCutState.base (D : GraphCutState F A B J) (a a' : A → F) : ℂ :=
  D.norm * star D.norm * (Fintype.card (B → F) : ℂ) * D.phase.χ (D.qa a - D.qa a')

theorem GraphCutState.cross (D : GraphCutState F A B J) (j : J) (a a' : A → F) :
    crossReduction (D.state j) (D.state j) a a' =
      if D.cut *ᵥ (a-a') = 0 then
        D.base a a' * D.phase.χ (dotProduct (D.za j) (a-a')) else 0 := by
  rw [GraphCutState.state,splitGraph_crossReduction]
  have he : (fun i => (D.cut *ᵥ a) i - (D.cut *ᵥ a') i + (D.zb j i - D.zb j i)) =
    D.cut *ᵥ (a-a') := by
    rw [mulVec_sub]
    ext i
    simp
  have hq : D.qa a + dotProduct (D.za j) a - (D.qa a' + dotProduct (D.za j) a') =
      (D.qa a - D.qa a') + dotProduct (D.za j) (a-a') := by
    rw [dotProduct_sub]
    ring
  rw [he,hq,D.phase.add]
  split <;> (try unfold GraphCutState.base) <;> ring

def graphTensorLocal {X Y W Z : Type} (u : X × W → ℂ) (v : Y × Z → ℂ) :
    (X × Y) × (W × Z) → ℂ := fun x => u (x.1.1,x.2.1) * v (x.1.2,x.2.2)

theorem graphTensor_crossReduction {X Y W Z : Type} [Fintype W] [Fintype Z]
    (u : X × W → ℂ) (v : Y × Z → ℂ) (a b : X × Y) :
    crossReduction (graphTensorLocal u v) (graphTensorLocal u v) a b =
      crossReduction u u a.1 b.1 * crossReduction v v a.2 b.2 := by
  rw [crossReduction,crossReduction,crossReduction,Fintype.sum_prod_type]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun z w => u (a.1,w) * star (u (b.1,w)) * (v (a.2,z) * star (v (b.2,z))))]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro z _
  simp only [graphTensorLocal,star_mul]
  ring

/-- The weighted tensor graph cut needs cancellation only on pairs of
kernel directions. All other off-diagonals are already zero branchwise. -/
theorem graphTensor_uniform (D : GraphCutState F A B J) (E' : GraphCutState E A' B' J)
    (w : J → ℂ) (hw : ∑ j, w j = 1)
    (hcancel : ∀ (d : A → F) (f : A' → E), D.cut *ᵥ d = 0 → E'.cut *ᵥ f = 0 →
      (d ≠ 0 ∨ f ≠ 0) →
      (∑ j, w j * (D.phase.χ (dotProduct (D.za j) d) * E'.phase.χ (dotProduct (E'.za j) f))) = 0)
    (a b : (A → F) × (A' → E)) :
    (∑ j, w j * crossReduction (graphTensorLocal (D.state j) (E'.state j))
      (graphTensorLocal (D.state j) (E'.state j)) a b) =
        if a = b then
          (D.norm * star D.norm * (Fintype.card (B → F) : ℂ)) *
          (E'.norm * star E'.norm * (Fintype.card (B' → E) : ℂ)) else 0 := by
  simp_rw [graphTensor_crossReduction,GraphCutState.cross]
  by_cases h : a = b
  · subst b
    simp only [sub_self,mulVec_zero,ite_true,dotProduct_zero,D.phase.zero,E'.phase.zero,mul_one,
      GraphCutState.base]
    rw [← Finset.sum_mul,hw,one_mul]
  · have hn : a.1-b.1 ≠ 0 ∨ a.2-b.2 ≠ 0 := by
      contrapose! h
      exact Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)
    rw [if_neg h]
    by_cases hx : D.cut *ᵥ (a.1-b.1) = 0
    · by_cases hy : E'.cut *ᵥ (a.2-b.2) = 0
      · simp only [hx,hy,ite_true]
        calc
          _ = (D.base a.1 b.1 * E'.base a.2 b.2) *
              ∑ j, w j * (D.phase.χ (dotProduct (D.za j) (a.1-b.1)) *
                E'.phase.χ (dotProduct (E'.za j) (a.2-b.2))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = 0 := by rw [hcancel _ _ hx hy hn,mul_zero]
      · simp [hx,hy]
    · simp [hx]

theorem graphTensor_uniform_decEq [DecidableEq B] [DecidableEq B']
    (D : GraphCutState F A B J) (E' : GraphCutState E A' B' J)
    (w : J → ℂ) (hw : ∑ j, w j = 1)
    (hcancel : ∀ (d : A → F) (f : A' → E), D.cut *ᵥ d = 0 → E'.cut *ᵥ f = 0 →
      (d ≠ 0 ∨ f ≠ 0) →
      (∑ j, w j * (D.phase.χ (dotProduct (D.za j) d) * E'.phase.χ (dotProduct (E'.za j) f))) = 0)
    (a b : (A → F) × (A' → E)) :
    (∑ j, w j * crossReduction (graphTensorLocal (D.state j) (E'.state j))
      (graphTensorLocal (D.state j) (E'.state j)) a b) =
        if a = b then
          (D.norm * star D.norm * (Fintype.card (B → F) : ℂ)) *
          (E'.norm * star E'.norm * (Fintype.card (B' → E) : ℂ)) else 0 := by
  have hh := graphTensor_uniform D E' w hw hcancel a b
  have hB : (@Pi.instFintype B (fun _ => F) (Classical.decEq B) _ _) =
      (inferInstance : Fintype (B → F)) := Subsingleton.elim _ _
  have hB' : (@Pi.instFintype B' (fun _ => E) (Classical.decEq B') _ _) =
      (inferInstance : Fintype (B' → E)) := Subsingleton.elim _ _
  rw [hB,hB'] at hh
  exact hh

#print axioms graphTensor_uniform
end
end Vienna35
