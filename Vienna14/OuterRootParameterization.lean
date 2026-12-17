module
public import Vienna14.OuterPowerBasis
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators Matrix
def powerBasisCoordinatePolynomial {A : Type*} [Ring A] [Algebra ℝ A]
    (pb : PowerBasis ℝ A) (z : A) : Polynomial ℝ :=
  ∑ i : Fin pb.dim, Polynomial.monomial i.val (pb.basis.repr z i)

theorem aeval_powerBasisCoordinatePolynomial {A : Type*} [Ring A] [Algebra ℝ A]
    (pb : PowerBasis ℝ A) (z : A) :
    Polynomial.aeval pb.gen (powerBasisCoordinatePolynomial pb z) = z := by
  rw [powerBasisCoordinatePolynomial,map_sum]
  simp only [Polynomial.aeval_monomial,← Algebra.smul_def,← pb.basis_eq_pow]
  exact pb.basis.sum_repr z

theorem powerBasisCoordinatePolynomial_degree_lt {A : Type*} [Ring A] [Algebra ℝ A]
    (pb : PowerBasis ℝ A) (h : 0 < pb.dim) (z : A) :
    (powerBasisCoordinatePolynomial pb z).natDegree < pb.dim := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt h zero_lt_one)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.isLt)

theorem outerPowerBasis_minpoly_eq_charpoly {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) (U : ℝ)
    (hsep : ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom U)).Separable) :
    minpoly ℝ (outerPowerBasis H d hd U hsep).gen =
      (outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom U) := by
  classical
  let pb := outerPowerBasis H d hd U hsep
  let _ := Module.Free.of_basis pb.basis
  let _ := pb.finite
  rw [← charpoly_leftMulMatrix pb,outerWeightedCharpoly_eq_regular_at H d hd U]
  change ((Algebra.leftMulMatrix pb.basis) (outerWeightedElement H d U)).charpoly = _
  rw [Algebra.leftMulMatrix_apply,Algebra.leftMulMatrix_apply,
    LinearMap.charpoly_toMatrix,LinearMap.charpoly_toMatrix]

def outerCoordinatePolynomial {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) (U : ℝ)
    (hsep : ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom U)).Separable)
    (i : Fin M) : Polynomial ℝ :=
  powerBasisCoordinatePolynomial (outerPowerBasis H d hd U hsep)
    (Ideal.Quotient.mk (purePowerIdeal (d-1) (outerCriticalRealRelations H d U)) (X i))

theorem outerCoordinatePolynomial_degree_lt {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) (U : ℝ)
    (hsep : ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom U)).Separable)
    (i : Fin M) : (outerCoordinatePolynomial H d hd U hsep i).natDegree < (d-1)^M := by
  exact powerBasisCoordinatePolynomial_degree_lt (outerPowerBasis H d hd U hsep)
    (pow_pos (by omega) _) _

def purePowerRealCharacter {κ : Type*} [Fintype κ] (q : ℕ)
    (g : κ → MvPolynomial κ ℝ) (x : κ → ℝ)
    (hx : ∀ i, x i^q = eval x (g i)) : PurePowerQuotient q g →ₐ[ℝ] ℝ :=
  Ideal.Quotient.liftₐ _ (aeval x) (by
    intro p hp
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    rw [← hc,map_sum]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [map_mul,map_sub,map_pow,aeval_X]
    change (aeval x) (c i) * (x i^q - eval x (g i)) = 0
    rw [hx,sub_self,mul_zero])

theorem purePowerRealCharacter_mk {κ : Type*} [Fintype κ] (q : ℕ)
    (g : κ → MvPolynomial κ ℝ) (x : κ → ℝ)
    (hx : ∀ i, x i^q = eval x (g i)) (P : MvPolynomial κ ℝ) :
    purePowerRealCharacter q g x hx (Ideal.Quotient.mk (purePowerIdeal q g) P) = eval x P := by
  rfl

/-- Exact real-root parameterization of the outer critical relations.
The coordinate polynomials are calculated in the actual cyclic quotient basis. -/
theorem outer_critical_points_iff_weighted_roots {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) (U : ℝ)
    (hsep : ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom U)).Separable)
    (x : Fin M → ℝ) :
    (∀ i, x i^(d-1) = eval x (outerCriticalRealRelations H d U i)) ↔
      ∃ α : ℝ, ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom U)).eval α = 0 ∧
        ∀ i, x i = (outerCoordinatePolynomial H d hd U hsep i).eval α := by
  classical
  let pb := outerPowerBasis H d hd U hsep
  let I := purePowerIdeal (d-1) (outerCriticalRealRelations H d U)
  let Q := Ideal.Quotient.mkₐ ℝ I
  have hmin := outerPowerBasis_minpoly_eq_charpoly H d hd U hsep
  change minpoly ℝ pb.gen = _ at hmin
  have hcoord (i : Fin M) : Polynomial.aeval pb.gen (outerCoordinatePolynomial H d hd U hsep i) =
      Q (X i) := aeval_powerBasisCoordinatePolynomial pb _
  constructor
  · intro hx
    let f := purePowerRealCharacter (d-1) (outerCriticalRealRelations H d U) x hx
    refine ⟨f pb.gen, ?_,fun i => ?_⟩
    · rw [← hmin]
      change Polynomial.aeval (f pb.gen) (minpoly ℝ pb.gen) = 0
      rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
    · have he := congrArg f (hcoord i)
      rw [← Polynomial.aeval_algHom_apply] at he
      change (Polynomial.aeval (f pb.gen)) (outerCoordinatePolynomial H d hd U hsep i) = _ at he
      rw [show f (Q (X i)) = x i by
        change f (Ideal.Quotient.mk I (X i)) = x i
        exact (purePowerRealCharacter_mk (d-1) _ x hx (X i)).trans (eval_X i)] at he
      exact he.symm
  · rintro ⟨α,ha,hx⟩ i
    have ha' : Polynomial.aeval α (minpoly ℝ pb.gen) = 0 := by rw [hmin]; exact ha
    let f := pb.lift α ha'
    have hX (j : Fin M) : f (Q (X j)) = x j := by
      rw [← hcoord,pb.lift_aeval]
      exact (hx j).symm
    have he : f.comp Q = aeval x := by
      ext j
      change f (Q (X j)) = _
      rw [hX,aeval_X]
    have hrel : Q (X i ^ (d-1) - outerCriticalRealRelations H d U i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    have H := congrArg f hrel
    change (f.comp Q) _ = f 0 at H
    rw [he,map_zero,map_sub,map_pow,aeval_X,sub_eq_zero] at H
    exact H

end Vienna14
#print axioms Vienna14.outer_critical_points_iff_weighted_roots
