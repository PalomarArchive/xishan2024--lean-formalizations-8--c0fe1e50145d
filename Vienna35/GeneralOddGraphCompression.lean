module
public import Vienna35.GraphProductCut
public import Vienna35.GraphJointCancellation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finite
@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
open Matrix

abbrev CutKer {F A B : Type} [Field F] [Fintype A] (M : Matrix B A F) :=
  LinearMap.ker M.mulVecLin

def dotDual {F A B : Type} [Field F] [Fintype A] (M : Matrix B A F)
    (z : A → F) : Module.Dual F (CutKer M) where
  toFun x := dotProduct z x.val
  map_add' x y := dotProduct_add z x.val y.val
  map_smul' r x := by simp only [RingHom.id_apply]; exact dotProduct_smul r z x.val

instance finite_cut_dual {F K : Type} [Field F] [Finite F] [AddCommGroup K] [Module F K]
    [Finite K] : Finite (Module.Dual F K) :=
  Finite.of_injective (fun f : Module.Dual F K => (f : K → F))
    (fun _ _ h => LinearMap.ext (congrFun h))

theorem card_dual_eq {F K : Type} [Field F] [Fintype F] [AddCommGroup K] [Module F K]
    [Finite K] :
    Nat.card (Module.Dual F K) = Nat.card K := by
  let : Module.Finite F K := Module.Finite.of_finite
  let := Fintype.ofFinite K
  let := Fintype.ofFinite (Module.Dual F K)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := Module.Dual F K),
    Module.card_eq_pow_finrank (K := F) (V := K), Subspace.dual_finrank_eq]

variable {I : Type} [Fintype I] {F : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
variable {n : ℕ}

abbrev GraphLabels (n : ℕ) (F : I → Type) := ∀ i, Fin n → F i

abbrev GraphBalancedCut (n : ℕ) := {S : Finset (Fin n) // S.card = n/2}

variable (M : ∀ (S : GraphBalancedCut n) (i : I), Matrix {j : Fin n // j ∉ S.val} ↥S.val (F i))

abbrev GraphCutRecord (S : GraphBalancedCut n) :=
  ∀ i, Module.Dual (F i) (CutKer (M S i))

def graphCutRecord (z : GraphLabels n F) (S : GraphBalancedCut n) : GraphCutRecord M S :=
  fun i => dotDual (M S i) (fun a => z i a.val)

noncomputable instance recordFintype (S : GraphBalancedCut n) : Fintype (GraphCutRecord M S) :=
  by unfold GraphCutRecord; exact Fintype.ofFinite _

theorem graphCutRecord_card (S : GraphBalancedCut n) :
    Fintype.card (GraphCutRecord M S) = ∏ i, Fintype.card (CutKer (M S i)) := by
  simp only [← Nat.card_eq_fintype_card]
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl (fun i _ => card_dual_eq)

theorem sum_cut_label_phase_zero {E : Type} [Field E] [Fintype E]
    {n : ℕ} (S : Finset (Fin n)) (P : FieldPhase E) (x : ↥S → E) (hx : x ≠ 0) :
    (∑ z : Fin n → E, P.χ (dotProduct (fun a : ↥S => z a.val) x)) = 0 := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => E)
  let f : (↥S → E) → ℂ := fun z => P.χ (dotProduct z x)
  change (∑ z, f (e z).1) = 0
  rw [← Equiv.sum_comp e.symm (fun z => f (e z).1)]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hz : ∑ z, f z = 0 := by
    have H := phase_linear_sum P x
    rw [ite_eq_right hx] at H
    refine Eq.trans (Finset.sum_congr (Finset.ext fun _ => by simp) ?_) H
    intro z _
    exact congrArg P.χ (dotProduct_comm z x)
  rw [hz, mul_zero]

theorem sum_graph_label_phase_zero (P : ∀ i, FieldPhase (F i))
    (S : GraphBalancedCut n) (x : ∀ i, CutKer (M S i))
    (hx : ∃ i, (x i).val ≠ 0) :
    (∑ z : GraphLabels n F, ∏ i, (P i).χ ((graphCutRecord M z S i) (x i))) = 0 := by
  change (∑ z : ∀ i, Fin n → F i,
    ∏ i, (P i).χ (dotProduct (fun a : ↥S.val => z i a.val) (x i).val)) = 0
  rw [← Fintype.prod_sum (fun i (z : Fin n → F i) =>
    (P i).χ (dotProduct (fun a : ↥S.val => z a.val) (x i).val))]
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sum_cut_label_phase_zero S.val (P i) _ hi)

theorem compressed_graph_labels (P : ∀ i, FieldPhase (F i)) :
    ∃ R ≤ (∑ S : GraphBalancedCut n, ((∏ i, Fintype.card (CutKer (M S i))) - 1)) + 1,
      ∃ (f : Fin R → GraphLabels n F) (w : Fin R → ℝ),
        (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧
        ∀ (S : GraphBalancedCut n) (x : ∀ i, CutKer (M S i)),
          (∃ i, (x i).val ≠ 0) →
          (∑ j, (w j : ℂ) * ∏ i, (P i).χ ((graphCutRecord M (f j) S i) (x i))) = 0 := by
  let D := GraphLabels n F
  let N := Fintype.card D
  let w₀ : D → ℝ := fun _ => (N : ℝ)⁻¹
  have hN : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card D ≠ 0)
  have hs : ∑ z, w₀ z = 1 := by simp [w₀, N, hN]
  have hw : ∀ z, 0 ≤ w₀ z := fun _ => by positivity
  obtain ⟨J,inst,f,w,hcard,hpos,htot,hm⟩ :=
    compress_label_distributions (fun S => (0 : GraphCutRecord M S)) (graphCutRecord M) w₀ hw hs
  letI : Fintype J := inst
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, ?_,f ∘ e.symm,w ∘ e.symm,fun j => hpos _,?_,?_⟩
  · simpa only [card_nondefaultSlot, graphCutRecord_card] using hcard
  · exact (Equiv.sum_comp e.symm w).trans htot
  · intro S x hx
    let g : GraphCutRecord M S → ℂ := fun r => ∏ i, (P i).χ (r i (x i))
    calc
      _ = ∑ j, (w j : ℂ) * g (graphCutRecord M (f j) S) :=
        Equiv.sum_comp e.symm (fun j => (w j : ℂ) * g (graphCutRecord M (f j) S))
      _ = ∑ z, (w₀ z : ℂ) * g (graphCutRecord M z S) := by
        change (∑ j, (w j : ℂ) * g ((graphCutRecord M ∘ f) j S)) = _
        rw [record_weighted_indicator_expectation (graphCutRecord M ∘ f) w S g,
          record_weighted_indicator_expectation (graphCutRecord M) w₀ S g]
        simp_rw [hm]
      _ = 0 := by
        simp only [w₀]
        rw [← Finset.mul_sum, sum_graph_label_phase_zero M P S x hx, mul_zero]

#print axioms compressed_graph_labels
end
end Vienna35
