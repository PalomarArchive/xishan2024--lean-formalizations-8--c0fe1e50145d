module
public import Vienna14.DecisionModelPath
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section
noncomputable section
namespace Vienna14
open Matrix MvPolynomial
open scoped Matrix BigOperators

private def CoeffDegreeLE {σ τ υ : Type*} {R : Type*} [CommRing R]
    (φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)) (d : ℕ) (x : IntPolynomial σ) : Prop :=
  ∀ u, ((φ x).coeff u).totalDegree ≤ d

private theorem CoeffDegreeLE.add {σ τ υ R : Type*} [CommRing R]
    {φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)} {d : ℕ} {x y}
    (hx : CoeffDegreeLE φ d x) (hy : CoeffDegreeLE φ d y) : CoeffDegreeLE φ d (x+y) := by
  unfold CoeffDegreeLE at *
  intro u
  rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (totalDegree_add _ _).trans (max_le (hx u) (hy u))

private theorem CoeffDegreeLE.sub {σ τ υ R : Type*} [CommRing R]
    {φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)} {d : ℕ} {x y}
    (hx : CoeffDegreeLE φ d x) (hy : CoeffDegreeLE φ d y) : CoeffDegreeLE φ d (x-y) := by
  unfold CoeffDegreeLE at *
  intro u
  rw [map_sub,AddMonoidAlgebra.coeff_sub]
  exact (totalDegree_sub _ _).trans (max_le (hx u) (hy u))

private theorem CoeffDegreeLE.mul {σ τ υ R : Type*} [CommRing R]
    {φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)} {d e : ℕ} {x y}
    (hx : CoeffDegreeLE φ d x) (hy : CoeffDegreeLE φ e y) : CoeffDegreeLE φ (d+e) (x*y) := by
  unfold CoeffDegreeLE at *
  classical
  intro u
  rw [map_mul,MvPolynomial.coeff_mul]
  exact totalDegree_finsetSum_le (fun i _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hx i.1) (hy i.2)))

private theorem CoeffDegreeLE.sum {σ τ υ R ι : Type*} [CommRing R]
    (φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)) {d : ℕ} (s : Finset ι)
    (f : ι → IntPolynomial σ) (hf : ∀ i ∈ s, CoeffDegreeLE φ d (f i)) :
    CoeffDegreeLE φ d (∑ i ∈ s, f i) := by
  unfold CoeffDegreeLE at *
  intro u
  rw [map_sum,MvPolynomial.coeff_sum]
  exact totalDegree_finsetSum_le (fun i hi => hf i hi u)

private theorem CoeffDegreeLE.natCast {σ τ υ R : Type*} [CommRing R]
    (φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)) (n : ℕ) (d : ℕ) :
    CoeffDegreeLE φ d (n : IntPolynomial σ) := by
  classical
  unfold CoeffDegreeLE
  intro u
  rw [map_natCast, ← map_natCast (MvPolynomial.C : MvPolynomial υ R →+* MvPolynomial τ (MvPolynomial υ R)),
    MvPolynomial.coeff_C]
  split
  · rw [← map_natCast (MvPolynomial.C : R →+* MvPolynomial υ R),totalDegree_C]
    omega
  · simp

private def PartsCoeffDegreeLE {σ τ υ R ι κ : Type*} [CommRing R]
    (φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)) (d : ℕ) (A : PolyParts σ ι κ) : Prop :=
  ∀ i j, CoeffDegreeLE φ d (A.1 i j) ∧ CoeffDegreeLE φ d (A.2 i j)

private theorem PartsCoeffDegreeLE.mul {σ τ υ R ι κ η : Type*} [CommRing R] [Fintype κ]
    {φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)} {d e : ℕ}
    {A : PolyParts σ ι κ} {B : PolyParts σ κ η}
    (hA : PartsCoeffDegreeLE φ d A) (hB : PartsCoeffDegreeLE φ e B) :
    PartsCoeffDegreeLE φ (d+e) (polyMulParts A B) := by
  intro i j
  simp only [polyMulParts, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  refine ⟨CoeffDegreeLE.sub ?_ ?_, CoeffDegreeLE.add ?_ ?_⟩ <;> apply CoeffDegreeLE.sum
  · exact fun u _ => (hA i u).1.mul (hB u j).1
  · exact fun u _ => (hA i u).2.mul (hB u j).2
  · exact fun u _ => (hA i u).1.mul (hB u j).2
  · exact fun u _ => (hA i u).2.mul (hB u j).1

private theorem PartsCoeffDegreeLE.star {σ τ υ R ι κ : Type*} [CommRing R]
    {φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)} {d : ℕ} {A : PolyParts σ ι κ}
    (hA : PartsCoeffDegreeLE φ d A) : PartsCoeffDegreeLE φ d (polyAdjointParts A) := by
  intro i j
  refine ⟨(hA j i).1,?_⟩
  intro u
  change ((φ (-(A.2 j i))).coeff u).totalDegree ≤ d
  rw [map_neg,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,totalDegree_neg]
  exact (hA j i).2 u

private theorem CoeffDegreeLE.one_apply {σ τ υ R ι : Type*} [CommRing R] [DecidableEq ι]
    (φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)) (d : ℕ) (i j : ι) :
    CoeffDegreeLE φ d ((1 : PolyMatrix σ ι ι) i j) := by
  by_cases h : i = j
  · simpa [Matrix.one_apply, h] using CoeffDegreeLE.natCast φ 1 d
  · simpa [Matrix.one_apply, h] using CoeffDegreeLE.natCast φ 0 d

private theorem PartsCoeffDegreeLE.subIdentity {σ τ υ R ι : Type*} [CommRing R] [DecidableEq ι]
    {φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)} {d : ℕ} {A : PolyParts σ ι ι}
    (hA : PartsCoeffDegreeLE φ d A) : PartsCoeffDegreeLE φ d (polySubtractIdentity A) := by
  intro i j
  exact ⟨(hA i j).1.sub (CoeffDegreeLE.one_apply φ d i j), (hA i j).2⟩

private theorem PartsCoeffDegreeLE.traceResidual {σ τ υ R : Type*} [CommRing R]
    {φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)} {d k : ℕ}
    {A : PolyParts σ (Fin k) (Fin k)} (hA : PartsCoeffDegreeLE φ d A) :
    PartsCoeffDegreeLE φ d (polyTraceResidual A) := by
  intro i j
  simp only [polyTraceResidual, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hn := CoeffDegreeLE.natCast φ k 0
  have h1 := CoeffDegreeLE.one_apply φ 0 i j
  have ht₁ : CoeffDegreeLE φ d A.1.trace := CoeffDegreeLE.sum φ _ _ (fun i _ => (hA i i).1)
  have ht₂ : CoeffDegreeLE φ d A.2.trace := CoeffDegreeLE.sum φ _ _ (fun i _ => (hA i i).2)
  have he₁ := hn.mul (hA i j).1
  have he₂ := hn.mul (hA i j).2
  have hf₁ := ht₁.mul h1
  have hf₂ := ht₂.mul h1
  rw [zero_add] at he₁ he₂
  rw [add_zero] at hf₁ hf₂
  exact ⟨he₁.sub hf₁, he₂.sub hf₂⟩

private theorem PartsCoeffDegreeLE.frob {σ τ υ R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    {φ : IntPolynomial σ →+* MvPolynomial τ (MvPolynomial υ R)} {d : ℕ} {A : PolyParts σ ι κ}
    (hA : PartsCoeffDegreeLE φ d A) : CoeffDegreeLE φ (d+d) (polyFrobeniusSq A) := by
  refine CoeffDegreeLE.sum φ _ _ (fun i _ => CoeffDegreeLE.sum φ _ _ fun j _ => ?_)
  rw [pow_two, pow_two]
  exact ((hA i j).1.mul (hA i j).1).add ((hA i j).2.mul (hA i j).2)

private theorem nested_coefficient_decision_degree_bound_map {n k e : ℕ} {τ υ R : Type*} [CommRing R]
    {φ : IntPolynomial (DecisionCoord n k e) →+* MvPolynomial τ (MvPolynomial υ R)}
    {dX dA : ℕ}
    (hX : PartsCoeffDegreeLE φ dX (polyFrameVars n k e))
    (hA : ∀ i, PartsCoeffDegreeLE φ dA (polyErrorVars n k e i)) :
    CoeffDegreeLE φ (2*(dX+dA+dA+dX)) (codeDecisionPolynomial n k e) := by
  unfold codeDecisionPolynomial
  refine CoeffDegreeLE.add ?_ (CoeffDegreeLE.sum φ _ _ (fun i _ => CoeffDegreeLE.sum φ _ _ (fun j _ => ?_)))
  · have hIso := (hX.star.mul hX).subIdentity.frob
    exact (show CoeffDegreeLE φ (2*(dX+dA+dA+dX))
      (polyFrobeniusSq (polySubtractIdentity (polyMulParts
        (polyAdjointParts (polyFrameVars n k e)) (polyFrameVars n k e)))) from
      (fun u => (hIso u).trans (by omega)))
  · have h := (((hX.star.mul (hA i).star).mul (hA j)).mul hX).traceResidual.frob
    simpa only [two_mul] using h

theorem nested_error_coefficient_degree (n k e : ℕ) (u : FrameCoord n k →₀ ℕ) :
    ((decisionNested n k e).coeff u).totalDegree ≤ 4 := by
  let Y := ErrorCoord n e
  let X := FrameCoord n k
  let φ := (MvPolynomial.sumRingEquiv ℤ X Y).toRingHom.comp
    (MvPolynomial.rename (Sum.swap : Y ⊕ X → X ⊕ Y)).toRingHom
  have hf : CoeffDegreeLE φ 4 (codeDecisionPolynomial n k e) := by
    apply nested_coefficient_decision_degree_bound_map (φ := φ) (dX := 0) (dA := 1)
    · intro i j
      constructor <;> (intro v; simp [φ,polyFrameVars,MvPolynomial.sumRingEquiv_X_inl,MvPolynomial.coeff_X] <;> split <;> simp)
    · intro a i j
      constructor <;> (intro v; simp [φ,polyErrorVars,MvPolynomial.sumRingEquiv_X_inr,MvPolynomial.coeff_C]
                       split <;> simp [totalDegree_X])
  unfold decisionNested
  rw [MvPolynomial.coeff_map]
  exact (totalDegree_map_le_generic _ _).trans (hf u)

#print axioms nested_error_coefficient_degree
end Vienna14
