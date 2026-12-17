module
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LagrangeMultipliers
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Operator.Asymptotics
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Tactic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
@[expose] public section
section
namespace Vienna14
open Filter Asymptotics
open scoped Topology BigOperators
def quadraticApprox {E : Type*} [Add E] [SMul ℝ E] (a b c : E) (t : ℝ) : E :=
  a + t • b + t^2 • c
def HasQuadraticApprox {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E]
    (f : ℝ → E) (a b c : E) : Prop :=
  (fun t => f t - quadraticApprox a b c t) =o[𝓝 0] (fun t : ℝ => t^2)
namespace HasQuadraticApprox
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem sub {f g : ℝ → E} {a b c d e h : E}
    (hf : HasQuadraticApprox f a b c) (hg : HasQuadraticApprox g d e h) :
    HasQuadraticApprox (fun t => f t - g t) (a-d) (b-e) (c-h) := by
  have hp := Asymptotics.IsLittleO.sub
    (show (fun t => f t - quadraticApprox a b c t) =o[𝓝 0] _ from hf)
    (show (fun t => g t - quadraticApprox d e h t) =o[𝓝 0] _ from hg)
  refine hp.congr_left fun t => ?_
  simp only [quadraticApprox, smul_sub]
  abel
end HasQuadraticApprox
end Vienna14
end
section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Frame (n k : ℕ) := Matrix (Fin n) (Fin k) ℂ
def Isometry {n k : ℕ} (X : Frame n k) : Prop := Xᴴ * X = 1
def IsScalar {k : ℕ} (H : Square k) : Prop :=
  ∃ z : ℂ, H = z • (1 : Square k)
def compressedPair {n k : ℕ} (X : Frame n k) (A B : Square n) : Square k :=
  Xᴴ * Aᴴ * B * X
def Corrects {n k : ℕ} (X : Frame n k) (E : Submodule ℂ (Square n)) : Prop :=
  ∀ A ∈ E, ∀ B ∈ E, IsScalar (compressedPair X A B)
end Vienna14
end
section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix
def compress {n k : ℕ} (X : Frame n k) (H : Square n) : Square k :=
  Xᴴ * H * X
end Vienna14
end
section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
def boundedMonomial {ι : Type*} [Finite ι] (q : ℕ) (a : ι → Fin q) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
end Vienna14
end
section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
def exponentWeight {ι : Type*} [Fintype ι] (a : ι →₀ ℕ) : ℕ := ∑ i, a i
theorem exponentWeight_add {ι : Type*} [Fintype ι] (a b : ι →₀ ℕ) :
    exponentWeight (a + b) = exponentWeight a + exponentWeight b := by
  simp [exponentWeight, Finset.sum_add_distrib]
theorem exponentSplit {ι : Type*} [DecidableEq ι] [Fintype ι]
    (q : ℕ) (a : ι →₀ ℕ) (i : ι) (hi : q ≤ a i) :
    let s := a - Finsupp.single i q
    Finsupp.single i q + s = a ∧ exponentWeight s + q = exponentWeight a := by
  dsimp
  have he : Finsupp.single i q + (a - Finsupp.single i q) = a := by
    ext j
    by_cases hj : i = j
    · subst j
      simp [Nat.add_sub_of_le hi]
    · simp [Ne.symm hj]
  refine ⟨he, ?_⟩
  conv_rhs => rw [← he, exponentWeight_add]
  rw [show exponentWeight (Finsupp.single i q) = q by
    simp [exponentWeight,Finsupp.single_apply]]
  exact add_comm _ _
theorem largeExponent {ι : Type*} (q : ℕ) (a : ι →₀ ℕ)
    (h : ¬ ∀ i, a i < q) : ∃ i, q ≤ a i := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact ⟨i, Nat.le_of_not_gt hi⟩

def reductionCoordinates {ι R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (a : ι →₀ ℕ) : (ι → Fin q) → R := by
  classical
  exact if h : ∀ i, a i < q then
    fun b => if b = (fun i => ⟨a i,h i⟩) then 1 else 0
  else
    let hbad := largeExponent q a h
    let i := hbad.choose
    let s := a - Finsupp.single i q
    fun b => ∑ u ∈ (g i).support.attach,
      (g i).coeff u.1 * reductionCoordinates q g hg (s + u.1) b
termination_by exponentWeight a
decreasing_by
  classical
  rw [exponentWeight_add]
  have hs := (exponentSplit q a i hbad.choose_spec).2
  have hu := (le_totalDegree u.2).trans_lt (hg i)
  rw [Finsupp.sum_fintype _ _ (by simp)] at hu
  change exponentWeight u.1 < q at hu
  change exponentWeight s + q = exponentWeight a at hs
  change exponentWeight s + exponentWeight u.1 < exponentWeight a
  omega
end Vienna14
end
section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
def reductionMatrix {ι R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (W : MvPolynomial ι R) : Matrix (ι → Fin q) (ι → Fin q) R :=
  fun a b => ∑ u ∈ W.support, W.coeff u *
    reductionCoordinates q g hg (boundedMonomial q a + u) b
end Vienna14
end
section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
theorem totalDegree_pderiv_le_ring {ι R : Type*} [Fintype ι] [CommRing R]
    (P : MvPolynomial ι R) (i : ι) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  rw [show pderiv i P = ∑ u ∈ P.support, pderiv i (monomial u (P.coeff u)) by
    rw [← map_sum, support_sum_monomial_coeff]]
  apply totalDegree_finsetSum_le
  intro u hu
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  have he := le_totalDegree hu
  rw [Finsupp.sum_fintype _ _ (by simp)] at he ⊢
  exact (Finset.sum_le_sum (fun j _ => Nat.sub_le _ _)).trans he
def symbolicRelations {ι R : Type*} [CommRing R]
    (P : MvPolynomial ι R) (T6 : R) (i : ι) : MvPolynomial ι R :=
  C T6 * pderiv i P
theorem symbolicRelations_degree {ι R : Type*} [Fintype ι] [CommRing R]
    (P : MvPolynomial ι R) (hP : P.totalDegree ≤ 4) (T6 : R) (i : ι) :
    (symbolicRelations P T6 i).totalDegree < 5 := by
  exact (totalDegree_mul _ _).trans_lt (by
    rw [totalDegree_C,zero_add]
    exact ((totalDegree_pderiv_le_ring P i).trans hP).trans_lt (by decide))
def symbolicObjective {ι R : Type*} [Fintype ι] [CommRing R]
    (P : MvPolynomial ι R) (T C0 : R) : MvPolynomial ι R :=
  C C0 - C T * P - ∑ i, X i ^ 6
end Vienna14
end
section
noncomputable section
namespace Vienna14
open scoped BigOperators
theorem totalDegree_map_le_generic {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  by
    classical
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset f P)
end Vienna14
end
section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
@[expose] def reductionTraceMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (W : MvPolynomial ι R) : Matrix (ι → Fin q) (ι → Fin q) R :=
  fun a b => Matrix.trace (reductionMatrix q g hg
    (W * monomial (boundedMonomial q a + boundedMonomial q b) 1))
open MvPolynomial
open scoped BigOperators
theorem map_totalDegree_le_aux {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)
end Vienna14
end
section
noncomputable section
namespace Vienna14
open Matrix MvPolynomial
open scoped Matrix BigOperators
abbrev DecisionCoord (n k e : ℕ) :=
  (Fin e × Fin n × Fin n × Bool) ⊕ (Fin n × Fin k × Bool)
abbrev IntPolynomial (σ : Type*) := MvPolynomial σ ℤ
abbrev PolyMatrix (σ ι κ : Type*) := Matrix ι κ (IntPolynomial σ)
abbrev PolyParts (σ ι κ : Type*) := PolyMatrix σ ι κ × PolyMatrix σ ι κ
def polyMulParts {σ ι κ η : Type*} [Fintype κ] (A : PolyParts σ ι κ) (B : PolyParts σ κ η) :
    PolyParts σ ι η := (A.1*B.1-A.2*B.2, A.1*B.2+A.2*B.1)
def polyAdjointParts {σ ι κ : Type*} (A : PolyParts σ ι κ) : PolyParts σ κ ι :=
  (A.1.transpose, -A.2.transpose)
def polySubtractIdentity {σ ι : Type*} [DecidableEq ι] (A : PolyParts σ ι ι) :
    PolyParts σ ι ι := (A.1-1, A.2)
def polyTraceResidual {σ : Type*} {k : ℕ} (A : PolyParts σ (Fin k) (Fin k)) :
    PolyParts σ (Fin k) (Fin k) :=
  ((k : IntPolynomial σ) • A.1 - A.1.trace • 1,
   (k : IntPolynomial σ) • A.2 - A.2.trace • 1)
def polyFrobeniusSq {σ ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : PolyParts σ ι κ) : IntPolynomial σ :=
  ∑ i, ∑ j, ((A.1 i j)^2 + (A.2 i j)^2)
def polyFrameVars (n k e : ℕ) : PolyParts (DecisionCoord n k e) (Fin n) (Fin k) :=
  (fun i j => MvPolynomial.X (.inr (i,j,false)), fun i j => MvPolynomial.X (.inr (i,j,true)))
def polyErrorVars (n k e : ℕ) (a : Fin e) : PolyParts (DecisionCoord n k e) (Fin n) (Fin n) :=
  (fun i j => MvPolynomial.X (.inl (a,i,j,false)),
    fun i j => MvPolynomial.X (.inl (a,i,j,true)))
def codeDecisionPolynomial (n k e : ℕ) : IntPolynomial (DecisionCoord n k e) :=
  let X := polyFrameVars n k e
  let A := polyErrorVars n k e
  polyFrobeniusSq (polySubtractIdentity (polyMulParts (polyAdjointParts X) X)) +
    ∑ i, ∑ j, polyFrobeniusSq (polyTraceResidual (polyMulParts
      (polyMulParts (polyMulParts (polyAdjointParts X) (polyAdjointParts (A i))) (A j)) X))
end Vienna14
end
section
namespace Vienna14
open Matrix
open scoped Matrix BigOperators
abbrev FrameCoord (n k : ℕ) := Fin n × Fin k × Bool
end Vienna14
end
section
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
end
section
noncomputable section
namespace Vienna14
open MvPolynomial
abbrev ErrorCoord (n e : ℕ) := Fin e × Fin n × Fin n × Bool
def coordinatesToErrors {n e : ℕ} (a : ErrorCoord n e → ℝ) : Fin e → Square n :=
  fun r i j => ⟨a (r,i,j,false),a (r,i,j,true)⟩
def decisionNestedInt (n k e : ℕ) : MvPolynomial (FrameCoord n k) (MvPolynomial (ErrorCoord n e) ℤ) :=
  (sumRingEquiv ℤ (FrameCoord n k) (ErrorCoord n e))
    (rename Sum.swap (codeDecisionPolynomial n k e))
def correctsCoordinates (n k e : ℕ) (a : ErrorCoord n e → ℝ) : Prop :=
  ∃ X : Frame n k, Isometry X ∧
    Corrects X (Submodule.span ℂ (Set.range (coordinatesToErrors a)))
end Vienna14
end
section
noncomputable section
namespace Vienna14
open Polynomial
def rationalLeadingCharpolyVariations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℚ)) : ℕ :=
  List.signVariations ((List.range (Fintype.card ι + 1)).reverse.map
    fun i => (M.charpoly.coeff i).leadingCoeff)
open MvPolynomial
theorem rationalRelationsDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℚ) (hP : P.totalDegree ≤ 4) :
    ∀ i, (symbolicRelations (map Polynomial.C P)
      (Polynomial.C (-1 / 6) * Polynomial.X) i).totalDegree < 5 :=
  symbolicRelations_degree _ ((map_totalDegree_le_aux Polynomial.C P).trans hP) _

def rationalInnerTraceMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℚ) (hP : P.totalDegree ≤ 4) (C₁ : ℚ) (power : ℕ) :
    Matrix (ι → Fin 5) (ι → Fin 5) (Polynomial ℚ) :=
  reductionTraceMatrix 5
    (symbolicRelations (map Polynomial.C P) (Polynomial.C (-1 / 6) * Polynomial.X))
    (rationalRelationsDegree P hP)
    (symbolicObjective (map Polynomial.C P) Polynomial.X (Polynomial.C C₁) ^ power)
open MvPolynomial
def rationalLeadingCoefficientSignature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℚ)) : ℤ :=
  (rationalLeadingCharpolyVariations M : ℤ) - (rationalLeadingCharpolyVariations (-M) : ℤ)
end Vienna14
end
section
noncomputable section
namespace Vienna14
open MvPolynomial
def modelRationalInnerPolynomial (n k e : ℕ) (a : ErrorCoord n e → ℤ) :
    MvPolynomial (FrameCoord n k) ℚ :=
  map ((eval (fun i => (a i : ℚ))).comp (map (Int.castRingHom ℚ))) (decisionNestedInt n k e)
theorem modelRationalInnerPolynomial_degree (n k e : ℕ) (a : ErrorCoord n e → ℤ) :
    (modelRationalInnerPolynomial n k e a).totalDegree ≤ 4 :=
  (totalDegree_map_le_generic _ _).trans (decisionPolynomial_bidegree (n := n) (k := k) (e := e)).2
abbrev integerModelRationalCoefficientTest (n k e : ℕ) (a : ErrorCoord n e → ℤ) : Prop :=
  0 < rationalLeadingCoefficientSignature
      (rationalInnerTraceMatrix (modelRationalInnerPolynomial n k e a)
        (modelRationalInnerPolynomial_degree n k e a) ((k : ℚ) + 1) 2) +
      rationalLeadingCoefficientSignature
      (rationalInnerTraceMatrix (modelRationalInnerPolynomial n k e a)
        (modelRationalInnerPolynomial_degree n k e a) ((k : ℚ) + 1) 1)
end Vienna14
end
section
namespace Vienna14
def ExactGuaranteedCode (n e k : ℕ) : Prop :=
  (∀ A : Fin e → Square n, ∃ X : Frame n k, Isometry X ∧
    Corrects X (Submodule.span ℂ (Set.range A))) ∧
  ∃ A : Fin e → Square n, LinearIndependent ℂ A ∧ ∀ (j : ℕ) (X : Frame n j),
    Isometry X → Corrects X (Submodule.span ℂ (Set.range A)) → j ≤ k
end Vienna14
end
section
namespace Vienna35
open scoped BigOperators
variable {ι A : Type*} (p : Equiv.Perm ι)
abbrev Cycles := Quotient (Equiv.Perm.SameCycle.setoid p)
open scoped Classical in
 noncomputable def cycleCount [Fintype ι] : ℕ := Fintype.card (Cycles p)
variable {S : Type*}
end Vienna35
end
section
namespace Vienna35
open scoped BigOperators Classical
variable {ι S A U : Type*} [Fintype S] [Fintype ι] [Fintype A] [Fintype U]
noncomputable def orderedProduct {M : Type*} [Monoid M] :
    (n : ℕ) → (Fin n → M) → M
  | 0, _ => 1
  | n+1, F => F 0 * orderedProduct n (fun i => F i.succ)
section SwapTerms
variable {Cut : Type*} [Fintype Cut]
noncomputable def blockPerm (left right : ι) (inCut : Cut → S → Prop) :
    Option Cut → S → Equiv.Perm ι
  | none, _ => 1
  | some cut, site => if inCut cut site then Equiv.swap left right else 1
end SwapTerms
end Vienna35
end
section
namespace Vienna35
open scoped BigOperators Matrix
open Matrix
variable {A B : Type*} [Fintype A] [Fintype B]
noncomputable def reduction (v : A × B → ℂ) : Matrix A A ℂ :=
  fun a x => ∑ b, v (a,b) * star (v (x,b))
end Vienna35
end
section
namespace Vienna35
open scoped BigOperators Matrix
open Matrix
abbrev Config (n d : ℕ) := Fin n → Fin d
abbrev LocalConfig {n : ℕ} (d : ℕ) (S : Finset (Fin n)) := (i : ↥S) → Fin d
abbrev ComplementConfig {n : ℕ} (d : ℕ) (S : Finset (Fin n)) :=
  (i : {i : Fin n // i ∉ S}) → Fin d
def cutEquiv {n d : ℕ} (S : Finset (Fin n)) :
    Config n d ≃ LocalConfig d S × ComplementConfig d S :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Fin d)
noncomputable def cutDensity {n d : ℕ} (v : Config n d → ℂ) (S : Finset (Fin n)) :
    Matrix (LocalConfig d S) (LocalConfig d S) ℂ :=
  reduction (v ∘ (cutEquiv S).symm)
def IsUnitState {n d : ℕ} (v : Config n d → ℂ) : Prop :=
  ∑ x, Complex.normSq (v x) = 1
def AME {n d : ℕ} (v : Config n d → ℂ) : Prop :=
  IsUnitState v ∧ ∀ S : Finset (Fin n), S.card = n / 2 →
    cutDensity v S = ((d ^ S.card : ℕ) : ℂ)⁻¹ • 1
end Vienna35
end
section
namespace Vienna35
open scoped BigOperators
abbrev halfCuts (n : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard (n / 2)
end Vienna35
end
section
namespace Vienna35
def cutoffOrder (D L : ℕ) : ℕ := (4 * D * L)^2
end Vienna35
end
section
namespace Vienna35
noncomputable section
open scoped BigOperators
def heightBase (n d : ℕ) : ℕ :=
   4 * d^(n/2) * (16 * n.choose (n/2) * (d^n)^2 + 1 + n.choose (n/2) * (d^n+d^n))
def heightBound (n d : ℕ) : ℕ :=
   (heightBase n d) ^ ((3*(d^n+d^n)).choose (d^n+d^n-1))
end
end Vienna35
end
section
namespace Vienna35
noncomputable section
open MeasureTheory
open scoped BigOperators Classical Matrix
set_option maxHeartbeats 800000
def cutWeightInt (C : ℕ) {T : Type*} : Option T → ℤ
  | none => C
  | some _ => -1
def integerMomentSum {S Cut I : Type*} [Fintype S] [Fintype Cut] [Fintype I]
    (n C d : ℕ) (left right : Fin n → I) (inCut : Cut → S → Prop) : ℤ :=
  ∑ p : Equiv.Perm I, ∑ x : Fin n → Option Cut,
    (∏ j, cutWeightInt C (x j)) *
      (d : ℤ) ^ (∑ k, cycleCount (p * orderedProduct n (fun j =>
         blockPerm (left j) (right j) inCut (x j) k)))
local instance (priority := 10000) instLocalAMEFiniteCriterionFin {n : ℕ} : DecidableEq (Fin n) := Classical.decEq _
local instance (priority := 10000) instLocalAMEFiniteCriterionReplica {s : ℕ} : DecidableEq (Fin s × Bool) := Classical.decEq _
def AMEnumerationInt (n d s : ℕ) : ℤ :=
  integerMomentSum s (n.choose (n/2)) d (fun j => (j,false)) (fun j => (j,true))
    (fun (T : halfCuts n) i => i ∈ T.1)
end
end Vienna35
end
section
namespace Vienna35.Eleven
instance factPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev F3 := ZMod 3
abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1
theorem quadraticCheckF4 : ∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r :=
  of_decide_eq_true rfl
instance factQuadraticIrreducibleF4 : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) :=
  ⟨quadraticCheckF4⟩
instance : DecidableEq F4 := fun a b =>
  if h : a.re = b.re ∧ a.im = b.im then isTrue (QuadraticAlgebra.ext h.1 h.2)
  else isFalse (fun he => h ⟨congrArg QuadraticAlgebra.re he, congrArg QuadraticAlgebra.im he⟩)
def gf4decode (x : Nat) : F4 := ⟨((x % 2 : Nat) : ZMod 2), ((x / 2 % 2 : Nat) : ZMod 2)⟩
def omega : F4 := gf4decode 2
def encodeOrder : Fin 11 → Nat := ![4,7,2,3,10,0,9,8,1,6,5]
def encodePolynomial : Fin 6 → F3 := ![2,2,1,2,0,1]
def ternaryM (i : Fin 11) (j : Fin 6) : F3 :=
  if h : j.val ≤ encodeOrder i ∧ encodeOrder i - j.val < 6 then
    encodePolynomial ⟨encodeOrder i - j.val,h.2⟩ else 0
def graphRow : Fin 11 → Nat := ![0,0,0,1,2,2,2,2,1,0,0]
def quaternaryG (i j : Fin 11) : F4 :=
  gf4decode (graphRow ⟨(j.val + 11 - i.val) % 11, Nat.mod_lt _ (by decide)⟩)
def u : Fin 11 → F4 := fun i => gf4decode (![0,0,3,2,3,1,2,3,0,1,0] i)
def v : Fin 11 → F4 := fun i => gf4decode (![0,0,0,3,3,3,2,2,3,1,1] i)
def ell : Fin 6 → F3 := ![0,1,2,1,1,0]
def m₀ : Fin 6 → F3 := ![1,0,2,0,0,1]
end Vienna35.Eleven
end
section
namespace Vienna35.Eleven
open Matrix
noncomputable section
def beta (t : Fin 6 → F3) (i : Fin 11) : F4 :=
  omega ^ (dotProduct ell t).val * u i + omega ^ (dotProduct m₀ t).val * v i
end
end Vienna35.Eleven
end
section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
structure FieldPhase (F : Type*) [Field F] [Fintype F] where
  χ : F → ℂ
  zero : χ 0 = 1
  add : ∀ a b, χ (a+b) = χ a * χ b
  star_neg : ∀ a, star (χ a) = χ (-a)
  sum_zero : ∑ a, χ a = 0
variable {F A B : Type*} [Field F] [Fintype F] [Fintype B]
end
end Vienna35
end
section
namespace Vienna35.Eleven
noncomputable section
open scoped BigOperators Classical
open Matrix
set_option maxHeartbeats 1500000
local instance elevenLocalFin6DecEq : DecidableEq (Fin 6) := Classical.decEq _
local instance elevenLocalFin5DecEq : DecidableEq (Fin 5) := Classical.decEq _
def zmodPairEquivF4 : ZMod 2 × ZMod 2 ≃ F4 := {
    toFun x := ⟨x.1,x.2⟩
    invFun x := (x.re,x.im)
    left_inv := fun x => by cases x; rfl
    right_inv := fun x => by cases x; rfl }
instance : Fintype F4 := Fintype.ofEquiv _ zmodPairEquivF4
theorem card_F4 : Fintype.card F4 = 4 := by
  rw [Fintype.card_congr zmodPairEquivF4.symm, Fintype.card_prod, ZMod.card]
def graphQuadratic {m : Nat} (index : Fin m → Fin 11) (x : Fin m → F4) : F4 :=
  ∑ i, ∑ j, if index i < index j then quaternaryG (index i) (index j) * x i * x j else 0
end
end Vienna35.Eleven
end
section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical ComplexConjugate
variable (F : Type*) [Field F] [Fintype F] [Algebra (ZMod (ringChar F)) F]
local instance finiteFieldRingCharNeZero : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
def traceAddChar : AddChar F ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom
theorem traceAddChar_nontrivial : traceAddChar F ≠ 0 := by
  obtain ⟨b,hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (a := 1) one_ne_zero
  simp only [one_mul] at hb
  intro h
  have hh := congrArg (fun ψ : AddChar F ℂ => ψ b) h
  have hh' : ZMod.stdAddChar (Algebra.trace (ZMod (ringChar F)) F b) = ZMod.stdAddChar (0 : ZMod (ringChar F)) := by
    simpa [traceAddChar] using hh
  exact hb (ZMod.injective_stdAddChar hh')
def finiteFieldPhase : FieldPhase F where
  χ := traceAddChar F
  zero := (traceAddChar F).map_zero_eq_one
  add := (traceAddChar F).map_add_eq_mul
  star_neg a := by
    let k := Algebra.trace (ZMod (ringChar F)) F a
    change star (ZMod.stdAddChar k) =
      ZMod.stdAddChar (Algebra.trace (ZMod (ringChar F)) F (-a))
    rw [map_neg]
    simp only [ZMod.stdAddChar_apply]
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    rfl
  sum_zero := AddChar.sum_eq_zero_iff_ne_zero.mpr (traceAddChar_nontrivial F)
end
end Vienna35
end
section
namespace Vienna35.Eleven
noncomputable section
open scoped BigOperators Classical
open Matrix
set_option maxHeartbeats 1500000
local instance physicalFin6DecEq : DecidableEq (Fin 6) := Classical.decEq _
local instance physicalFin5DecEq : DecidableEq (Fin 5) := Classical.decEq _
theorem f4char : ringChar F4 = 2 :=
  (Algebra.ringChar_eq (ZMod 2) F4).symm.trans (ZMod.ringChar_zmod_n 2)
instance : Algebra (ZMod (ringChar F4)) F4 := by
  rw [f4char]
  infer_instance
def manuscriptPhase : FieldPhase F4 := finiteFieldPhase F4
abbrev Alphabet := F3 × F4
def graphAmplitude (t : Fin 6 → F3) (y : Fin 11 → F4) : ℂ :=
  ((Nat.cast (Nat.succ (Nat.succ 0)) : ℂ)^11)⁻¹ * manuscriptPhase.χ (graphQuadratic id y + dotProduct (beta t) y)
def physicalState (x : Fin 11 → Alphabet) : ℂ :=
  ∑ t : Fin 6 → F3, ((3:ℂ)^3)⁻¹ *
    (if (fun i => ∑ j, ternaryM i j * t j) = (fun i => (x i).1) then 1 else 0) *
    graphAmplitude t (fun i => (x i).2)
def toFin12 : Alphabet ≃ Fin 12 := Fintype.equivFinOfCardEq (by
  rw [Fintype.card_prod, ZMod.card,card_F4])
def ameVector (x : Config 11 12) : ℂ :=
  physicalState (fun i => toFin12.symm (x i))
end
end Vienna35.Eleven
end
namespace Vienna14
noncomputable section
open Matrix
open scoped BigOperators Matrix

def blockCeil (n d : ℕ) : ℕ := (n+d-1)/d

def ExactDimensionalGuarantee (n e k : ℕ) : Prop :=
  (∀ a : Fin e → Square n, LinearIndependent ℂ a →
    ∃ X : Frame n k, Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range a))) ∧
  ∃ a : Fin e → Square n, LinearIndependent ℂ a ∧
    ∀ (j : ℕ) (X : Frame n j), Isometry X →
      Corrects X (Submodule.span ℂ (Set.range a)) → j ≤ k

abbrev binaryCodeFactor (n k e : ℕ) (v : ErrorCoord n e → ℤ) : ℕ := by
  classical
  exact if integerModelRationalCoefficientTest n k e v then 1 else 0
end
end Vienna14

namespace Vienna35
open scoped BigOperators Classical

def oddPrimeBound (k p : ℕ) : ℕ := if p = 2 then 2*k else k

def oddPrimes (k : ℕ) : Finset ℕ :=
  (Finset.range (2*k+1)).filter (fun p => p.Prime ∧ p ≤ oddPrimeBound k p)

def oddManuscriptM (k : ℕ) : ℕ :=
  ∏ p ∈ oddPrimes k, p ^ Nat.log p (oddPrimeBound k p)

def oddManuscriptJstar (k : ℕ) : ℕ :=
  ⌊((Nat.choose (2*k+1) k : ℚ) *
      ((∏ p ∈ oddPrimes k, (1 + (p : ℚ)⁻¹)) - 1))⌋₊
end Vienna35

open Vienna14 Vienna35 Vienna35.Eleven
open Matrix
open scoped BigOperators Matrix
namespace Palomar
theorem scalar_compression {n k m : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (H : Fin m → Square n) (hH : ∀ j, (H j)ᴴ = H j)
    (hbound : let h := (m+1)*k-n; let b := min h k; b*(2*h-b) ≤ m) :
    ∃ X : Frame n k, Isometry X ∧ ∀ j, IsScalar (compress X (H j)) := by
  sorry
theorem finite_rank_criterion (n k e : ℕ) (hk : 0 < k) :
    ∃ L : Set (ErrorCoord n e → ℤ), L.Finite ∧
      ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
        ∀ a ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (a i : ℝ))) →
          integerModelRationalCoefficientTest n k e a) := by
  sorry
theorem exact_many_errors {n e : ℕ} (hn0 : 0 < n) (hn : n ≤ e) (he : e ≤ n*n) :
    ExactGuaranteedCode n e 1 := by
  sorry
theorem exact_two_errors_13 : ExactGuaranteedCode 13 2 3 := by
  sorry
theorem exact_two_errors_18 : ExactGuaranteedCode 18 2 4 := by
  sorry
theorem ame_integer_criterion {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (∃ v : Config n d → ℂ, AME v) ↔
      let r := cutoffOrder (d^n) (heightBound n d)
      ((d^(n/2) : ℕ) : ℤ)^r * AMEnumerationInt n d r ≥
      (((2*r).factorial : ℕ) : ℤ) * (((n.choose (n/2) : ℕ) : ℤ) * (((d^(n/2) : ℕ) : ℤ)-1))^r := by
  sorry
theorem ame_11_12 : AME ameVector := by
  sorry
theorem ame_13_range {d : ℕ} (hd : 139 ≤ d) :
    ∃ v : Config 13 d → ℂ, AME v := by
  sorry

theorem ame_15_range {d : ℕ} (hd : 26671 ≤ d) :
    ∃ v : Config 15 d → ℂ, AME v := by
  sorry

theorem ame_odd_range {k d : ℕ} (hk : 0 < k) (hd : 1 + oddManuscriptM k * oddManuscriptJstar k ≤ d) :
    ∃ v : Config (2*k+1) d → ℂ, AME v := by
  sorry

theorem exact_worst_case {n e : ℕ} (hn : 0 < n) (he : e ≤ n*n) :
    let k := blockCeil n (e*e+1)
    let δ := (e*e+1)*k-n
    let b := min k δ
    if e < n then
      if k ≤ 2 ∨ b*(2*δ-b) ≤ e*e then
        ExactDimensionalGuarantee n e k
      else
        ∃ L : Finset (ErrorCoord n e → ℤ),
          L.card ≤ (3+4*e+8*(4*(2*n*k)+7)*5^(2*n*k))^(2*e*n^2) ∧
          ExactDimensionalGuarantee n e (k-1 + ∏ v ∈ L, binaryCodeFactor n k e v) ∧
          ∀ v ∈ L, binaryCodeFactor n k e v = 0 →
            LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ))) ∧
            ∀ j (X : Frame n j), Isometry X →
              Corrects X (Submodule.span ℂ (Set.range (coordinatesToErrors (fun i => (v i:ℝ))))) →
              j ≤ k-1
    else ExactDimensionalGuarantee n e 1 := by
  sorry

end Palomar
