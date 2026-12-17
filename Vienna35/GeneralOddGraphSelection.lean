module
public import Vienna35.GraphKernelAverage
public import Vienna35.GraphPhysicalSplit
public import Vienna35.GeneralOddGraphCompression
public import Vienna35.OddKernelSelection

@[expose] public section
namespace Vienna35
noncomputable section
open Matrix
open scoped BigOperators Classical

/-- Actual symmetric, zero-diagonal graph from independent entries on
the strict upper triangle. -/
def graphOfEdges {F : Type*} [Zero F] {n : ℕ} (g : StrictEdge n → F)
    (i j : Fin n) : F :=
  if h : i < j then g ⟨(i,j),h⟩ else if h' : j < i then g ⟨(j,i),h'⟩ else 0

theorem graphOfEdges_symm {F : Type*} [Zero F] {n : ℕ} (g : StrictEdge n → F) :
    ∀ i j, graphOfEdges g i j = graphOfEdges g j i := by
  intro i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [graphOfEdges,h,not_lt_of_gt h]
  · rfl
  · simp [graphOfEdges,h,not_lt_of_gt h]

theorem graphOfEdges_cut {F : Type*} [Field F] {n : ℕ}
    (S : Finset (Fin n)) (g : StrictEdge n → F) (a : ↥S) (b : {i : Fin n // i ∉ S}) :
    graphCutMatrix (graphOfEdges g) Subtype.val Subtype.val b a = cutSampleEntry S g b a := by
  have hne : a.val ≠ b.val := fun h => b.property (h ▸ a.property)
  rcases lt_or_gt_of_ne hne with h|h
  · simp [graphCutMatrix,graphOfEdges,cutSampleEntry,cutEdge,h,not_lt_of_gt h]
  · simp [graphCutMatrix,graphOfEdges,cutSampleEntry,cutEdge,h,not_lt_of_gt h]

theorem graphKernel_card_eq {F : Type} [Field F] [Fintype F] {n : ℕ} (S : Finset (Fin n))
    (g : StrictEdge n → F) :
    Fintype.card (CutKer (graphCutMatrix (graphOfEdges g) (fun a : ↥S => a.val)
        (fun j : {j : Fin n // j ∉ S} => j.val))) =
    Fintype.card {x : ↥S → F // ∀ b, rowDot x (cutSampleEntry S g b) = 0} := by
  let M := graphCutMatrix (graphOfEdges g) (fun a : ↥S => a.val)
    (fun b : {b : Fin n // b ∉ S} => b.val)
  suffices h : ∀ x : ↥S → F, x ∈ LinearMap.ker M.mulVecLin ↔
      ∀ b, rowDot x (cutSampleEntry S g b) = 0 by
    exact Fintype.card_congr (Equiv.subtypeEquivRight h)
  intro x
  rw [LinearMap.mem_ker]
  constructor
  · intro h b
    have hh := congrFun h b
    simpa [M,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,rowDot,graphOfEdges_cut,mul_comm] using hh
  · intro h
    funext b
    simpa [M,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,rowDot,graphOfEdges_cut,mul_comm] using h b

theorem card_graphBalancedCut (n k : ℕ) (hn : n = 2*k+1) :
    Fintype.card (GraphBalancedCut n) = Nat.choose n k := by
  have he : GraphBalancedCut n ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard k) :=
    Equiv.subtypeEquivRight fun S => by simp [Finset.mem_powersetCard, show n/2=k by omega]
  rw [Fintype.card_congr he,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem select_graphs_with_actual_budget {I : Type} [Fintype I] {F : I → Type}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] {n k : ℕ} (hk : 0 < k) (hn : n = 2*k+1) :
    ∃ G : ∀ i, Fin n → Fin n → F i,
      (∀ i x y, G i x y = G i y x) ∧
      ((∑ S : GraphBalancedCut n, ((∏ i, Fintype.card (CutKer
          (graphCutMatrix (G i) (fun x : ↥S.val => x.val)
            (fun j : {j : Fin n // j ∉ S.val} => j.val))))-1) : ℕ) : ℝ) ≤
        (Nat.choose n k : ℝ) * ((∏ i, (1 + (Fintype.card (F i) : ℝ)⁻¹))-1) := by
  let K (S : GraphBalancedCut n) (i : I) (g : StrictEdge n → F i) :=
    Fintype.card (CutKer (graphCutMatrix (graphOfEdges g)
      (fun x : ↥S.val => x.val) (fun j : {j : Fin n // j ∉ S.val} => j.val)))
  let L (i : I) := 1 + (Fintype.card (F i) : ℝ)⁻¹
  have hL (i : I) : 0 ≤ L i := by dsimp [L]; positivity
  have hK (S : GraphBalancedCut n) (i : I) (g : StrictEdge n → F i) :
      1 ≤ K S i g := Fintype.card_pos
  have hav (S : GraphBalancedCut n) (i : I) :
      (∑ g : StrictEdge n → F i, (K S i g : ℝ)) / Fintype.card (StrictEdge n → F i) ≤ L i := by
    simp_rw [K,graphKernel_card_eq]
    rw [average_graphCut_kernel hk hn S.val (by have := S.property; omega)]
    change 1 + _ ≤ 1 + _
    apply add_le_add_right
    have hq : 0 < (Fintype.card (F i) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [inv_eq_one_div, pow_succ, div_mul_eq_div_div]
    apply (div_le_div_iff_of_pos_right hq).2
    apply (div_le_iff₀ (pow_pos hq k)).2
    rw [one_mul]
    exact sub_le_self _ zero_le_one
  obtain ⟨g,hg⟩ := exists_kernel_defect_budget K L hL hK hav
  refine ⟨fun i => graphOfEdges (g i),fun i => graphOfEdges_symm _,?_⟩
  rw [card_graphBalancedCut n k hn] at hg
  exact hg

#print axioms select_graphs_with_actual_budget
end
end Vienna35
