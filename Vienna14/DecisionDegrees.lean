module
public import Vienna14.DecisionPolynomial
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section
noncomputable section
namespace Vienna14
open Matrix MvPolynomial
open scoped Matrix BigOperators

def DegreeLE {σ τ : Type*} {R : Type*} [CommRing R]
    (φ : IntPolynomial σ →+* MvPolynomial τ R) (d : ℕ) (x : IntPolynomial σ) : Prop :=
  (φ x).totalDegree ≤ d

theorem DegreeLE.add {σ τ R : Type*} [CommRing R]
    {φ : IntPolynomial σ →+* MvPolynomial τ R} {d : ℕ} {x y}
    (hx : DegreeLE φ d x) (hy : DegreeLE φ d y) : DegreeLE φ d (x+y) := by
  unfold DegreeLE at *
  rw [map_add]
  exact (totalDegree_add _ _).trans (max_le hx hy)

theorem DegreeLE.sub {σ τ R : Type*} [CommRing R]
    {φ : IntPolynomial σ →+* MvPolynomial τ R} {d : ℕ} {x y}
    (hx : DegreeLE φ d x) (hy : DegreeLE φ d y) : DegreeLE φ d (x-y) := by
  unfold DegreeLE at *
  rw [map_sub]
  exact (totalDegree_sub _ _).trans (max_le hx hy)

theorem DegreeLE.mul {σ τ R : Type*} [CommRing R]
    {φ : IntPolynomial σ →+* MvPolynomial τ R} {d e : ℕ} {x y}
    (hx : DegreeLE φ d x) (hy : DegreeLE φ e y) : DegreeLE φ (d+e) (x*y) := by
  unfold DegreeLE at *
  rw [map_mul]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hx hy)

theorem DegreeLE.sum {σ τ R ι : Type*} [CommRing R]
    (φ : IntPolynomial σ →+* MvPolynomial τ R) {d : ℕ} (s : Finset ι)
    (f : ι → IntPolynomial σ) (hf : ∀ i ∈ s, DegreeLE φ d (f i)) :
    DegreeLE φ d (∑ i ∈ s, f i) := by
  unfold DegreeLE at *
  rw [map_sum]
  exact totalDegree_finsetSum_le hf

theorem DegreeLE.natCast {σ τ R : Type*} [CommRing R]
    (φ : IntPolynomial σ →+* MvPolynomial τ R) (n : ℕ) (d : ℕ) :
    DegreeLE φ d (n : IntPolynomial σ) := by
  unfold DegreeLE
  rw [map_natCast, ← map_natCast (MvPolynomial.C : R →+* MvPolynomial τ R), totalDegree_C]
  exact Nat.zero_le d

def PartsDegreeLE {σ τ R ι κ : Type*} [CommRing R]
    (φ : IntPolynomial σ →+* MvPolynomial τ R) (d : ℕ) (A : PolyParts σ ι κ) : Prop :=
  ∀ i j, DegreeLE φ d (A.1 i j) ∧ DegreeLE φ d (A.2 i j)

theorem PartsDegreeLE.mul {σ τ R ι κ η : Type*} [CommRing R] [Fintype κ]
    {φ : IntPolynomial σ →+* MvPolynomial τ R} {d e : ℕ}
    {A : PolyParts σ ι κ} {B : PolyParts σ κ η}
    (hA : PartsDegreeLE φ d A) (hB : PartsDegreeLE φ e B) :
    PartsDegreeLE φ (d+e) (polyMulParts A B) := by
  intro i j
  simp only [polyMulParts, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  refine ⟨DegreeLE.sub ?_ ?_, DegreeLE.add ?_ ?_⟩ <;> apply DegreeLE.sum
  · exact fun u _ => (hA i u).1.mul (hB u j).1
  · exact fun u _ => (hA i u).2.mul (hB u j).2
  · exact fun u _ => (hA i u).1.mul (hB u j).2
  · exact fun u _ => (hA i u).2.mul (hB u j).1

theorem PartsDegreeLE.star {σ τ R ι κ : Type*} [CommRing R]
    {φ : IntPolynomial σ →+* MvPolynomial τ R} {d : ℕ} {A : PolyParts σ ι κ}
    (hA : PartsDegreeLE φ d A) : PartsDegreeLE φ d (polyAdjointParts A) := by
  intro i j
  exact ⟨(hA j i).1, by simpa [DegreeLE, polyAdjointParts] using (hA j i).2⟩

theorem DegreeLE.one_apply {σ τ R ι : Type*} [CommRing R] [DecidableEq ι]
    (φ : IntPolynomial σ →+* MvPolynomial τ R) (d : ℕ) (i j : ι) :
    DegreeLE φ d ((1 : PolyMatrix σ ι ι) i j) := by
  by_cases h : i = j
  · simpa [Matrix.one_apply, h] using DegreeLE.natCast φ 1 d
  · simpa [Matrix.one_apply, h] using DegreeLE.natCast φ 0 d

theorem PartsDegreeLE.subIdentity {σ τ R ι : Type*} [CommRing R] [DecidableEq ι]
    {φ : IntPolynomial σ →+* MvPolynomial τ R} {d : ℕ} {A : PolyParts σ ι ι}
    (hA : PartsDegreeLE φ d A) : PartsDegreeLE φ d (polySubtractIdentity A) := by
  intro i j
  exact ⟨(hA i j).1.sub (DegreeLE.one_apply φ d i j), (hA i j).2⟩

theorem PartsDegreeLE.traceResidual {σ τ R : Type*} [CommRing R]
    {φ : IntPolynomial σ →+* MvPolynomial τ R} {d k : ℕ}
    {A : PolyParts σ (Fin k) (Fin k)} (hA : PartsDegreeLE φ d A) :
    PartsDegreeLE φ d (polyTraceResidual A) := by
  intro i j
  simp only [polyTraceResidual, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hn := DegreeLE.natCast φ k 0
  have h1 := DegreeLE.one_apply φ 0 i j
  have ht₁ : DegreeLE φ d A.1.trace := DegreeLE.sum φ _ _ (fun i _ => (hA i i).1)
  have ht₂ : DegreeLE φ d A.2.trace := DegreeLE.sum φ _ _ (fun i _ => (hA i i).2)
  have he₁ := hn.mul (hA i j).1
  have he₂ := hn.mul (hA i j).2
  have hf₁ := ht₁.mul h1
  have hf₂ := ht₂.mul h1
  rw [zero_add] at he₁ he₂
  rw [add_zero] at hf₁ hf₂
  exact ⟨he₁.sub hf₁, he₂.sub hf₂⟩

theorem PartsDegreeLE.frob {σ τ R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    {φ : IntPolynomial σ →+* MvPolynomial τ R} {d : ℕ} {A : PolyParts σ ι κ}
    (hA : PartsDegreeLE φ d A) : DegreeLE φ (d+d) (polyFrobeniusSq A) := by
  refine DegreeLE.sum φ _ _ (fun i _ => DegreeLE.sum φ _ _ fun j _ => ?_)
  rw [pow_two, pow_two]
  exact ((hA i j).1.mul (hA i j).1).add ((hA i j).2.mul (hA i j).2)

theorem doubled_sum_bound (x a : ℕ) : (x+x)+(x+x) ≤ 2*(x+a+a+x) := by
  rw [two_mul]
  have h : x+x ≤ x+a+a+x :=
    Nat.add_le_add_right ((Nat.le_add_right x a).trans (Nat.le_add_right (x+a) a)) x
  exact Nat.add_le_add h h

theorem decision_degree_bound_map {n k e : ℕ} {τ R : Type*} [CommRing R]
    {φ : IntPolynomial (DecisionCoord n k e) →+* MvPolynomial τ R}
    {dX dA : ℕ}
    (hX : PartsDegreeLE φ dX (polyFrameVars n k e))
    (hA : ∀ i, PartsDegreeLE φ dA (polyErrorVars n k e i)) :
    DegreeLE φ (2*(dX+dA+dA+dX)) (codeDecisionPolynomial n k e) := by
  unfold codeDecisionPolynomial
  refine DegreeLE.add ?_ (DegreeLE.sum φ _ _ (fun i _ => DegreeLE.sum φ _ _ (fun j _ => ?_)))
  · have hIso := (hX.star.mul hX).subIdentity.frob
    exact (show DegreeLE φ (2*(dX+dA+dA+dX))
      (polyFrobeniusSq (polySubtractIdentity (polyMulParts
        (polyAdjointParts (polyFrameVars n k e)) (polyFrameVars n k e)))) from
      (show (φ _).totalDegree ≤ _ from hIso).trans (doubled_sum_bound dX dA))
  · have h := (((hX.star.mul (hA i).star).mul (hA j)).mul hX).traceResidual.frob
    simpa only [two_mul] using h

/-- Bidegree in the generator and frame coordinates of the integer decision
polynomial. The outer total degree treats the other group's variables as coefficients. -/
theorem decisionPolynomial_bidegree {n k e : ℕ} :
    let Y := Fin e × Fin n × Fin n × Bool
    let X := Fin n × Fin k × Bool
    ((MvPolynomial.sumRingEquiv ℤ Y X) (codeDecisionPolynomial n k e)).totalDegree ≤ 4 ∧
    ((MvPolynomial.sumRingEquiv ℤ X Y)
      (MvPolynomial.rename (Sum.swap : Y ⊕ X → X ⊕ Y) (codeDecisionPolynomial n k e))).totalDegree ≤ 4 := by
  let Y := Fin e × Fin n × Fin n × Bool
  let X := Fin n × Fin k × Bool
  let φ := (MvPolynomial.sumRingEquiv ℤ Y X).toRingHom
  let ψ := (MvPolynomial.sumRingEquiv ℤ X Y).toRingHom.comp
    (MvPolynomial.rename (Sum.swap : Y ⊕ X → X ⊕ Y)).toRingHom
  constructor
  · apply decision_degree_bound_map (φ := φ) (dX := 0) (dA := 1)
    · intro i j
      simp [DegreeLE, φ, polyFrameVars, MvPolynomial.sumRingEquiv_X_inr]
    · intro a i j
      simp [DegreeLE, φ, polyErrorVars, MvPolynomial.sumRingEquiv_X_inl, totalDegree_X]
  · apply decision_degree_bound_map (φ := ψ) (dX := 1) (dA := 0)
    · intro i j
      simp [DegreeLE, ψ, polyFrameVars, MvPolynomial.sumRingEquiv_X_inl, totalDegree_X]
    · intro a i j
      simp [DegreeLE, ψ, polyErrorVars, MvPolynomial.sumRingEquiv_X_inr]

end Vienna14
#print axioms Vienna14.decisionPolynomial_bidegree

