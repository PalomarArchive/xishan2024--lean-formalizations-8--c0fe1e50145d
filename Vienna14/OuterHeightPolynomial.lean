module
public import Vienna14.OuterCritical
public import Vienna14.ReductionCharpoly
public import Vienna14.PenaltyDetPolynomial
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
def polynomialInnerToOuter {R : Type*} [CommRing R] : Polynomial R →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom ((Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)).comp Polynomial.C)
    Polynomial.X

/-- Exchange the two variables of an iterated univariate polynomial. -/
def swapPolynomial {R : Type*} [CommRing R] :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom polynomialInnerToOuter
    (Polynomial.C Polynomial.X)

theorem swapPolynomial_eval {R : Type*} [CommRing R] (p : Polynomial (Polynomial R))
    (u z : R) :
    Polynomial.eval₂ (Polynomial.evalRingHom z) u (swapPolynomial p) =
      Polynomial.eval₂ (Polynomial.evalRingHom u) z p := by
  let f := Polynomial.eval₂RingHom (Polynomial.evalRingHom z) u
  let g := Polynomial.eval₂RingHom (Polynomial.evalRingHom u) z
  change (f.comp swapPolynomial) p = g p
  have he : f.comp swapPolynomial = g := by
    apply Polynomial.ringHom_ext
    · have hinner : f.comp polynomialInnerToOuter =
          Polynomial.evalRingHom u := by
        apply Polynomial.ringHom_ext <;> simp [f,polynomialInnerToOuter,Polynomial.eval₂RingHom,Polynomial.evalRingHom]
      intro a
      simp [swapPolynomial,g,Polynomial.eval₂RingHom]
      exact congrFun (congrArg DFunLike.coe hinner) a
    · simp [swapPolynomial,polynomialInnerToOuter,f,g,Polynomial.eval₂RingHom,Polynomial.evalRingHom]
  rw [he]

theorem swapPolynomial_involutive {R : Type*} [CommRing R] :
    Function.Involutive (swapPolynomial (R := R)) := by
  have he : (swapPolynomial (R := R)).comp swapPolynomial = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · have hinner : (swapPolynomial (R := R)).comp
          polynomialInnerToOuter = Polynomial.C := by
        apply Polynomial.ringHom_ext <;>
          simp [swapPolynomial,polynomialInnerToOuter,Polynomial.eval₂RingHom]
      intro a
      simp [swapPolynomial,polynomialInnerToOuter,Polynomial.eval₂RingHom]
      exact congrFun (congrArg DFunLike.coe hinner) a
    · simp [swapPolynomial,polynomialInnerToOuter,Polynomial.eval₂RingHom]
  intro a
  exact congrFun (congrArg DFunLike.coe he) a


def outerRelations {κ : Type*} (H : MvPolynomial κ ℝ) (d : ℕ)
    (i : κ) : MvPolynomial κ (Polynomial ℝ) :=
  1 + C (Polynomial.C (1/(d:ℝ)) * Polynomial.X) * map Polynomial.C (pderiv i H)

theorem outerRelations_degree {κ : Type*} [Fintype κ] (H : MvPolynomial κ ℝ) (d : ℕ)
    (hd : H.totalDegree < d-1) (i : κ) : (outerRelations H d i).totalDegree < d-1 := by
  unfold outerRelations
  apply (totalDegree_add _ _).trans_lt
  rw [max_lt_iff,totalDegree_one]
  refine ⟨by omega, (totalDegree_mul _ _).trans_lt ?_⟩
  rw [totalDegree_C,zero_add]
  exact ((totalDegree_map_le_generic Polynomial.C _).trans (totalDegree_pderiv_le H i)).trans_lt hd

/-- The manuscript's height polynomial A(U,z), with U outermost. No
denominator is cleared at this real-coefficient stage. -/
def outerHeightPolynomial {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℝ) (d : ℕ) (hd : H.totalDegree < d-1) :
    Polynomial (Polynomial ℝ) :=
  swapPolynomial (reductionMatrix (d-1) (outerRelations H d)
    (outerRelations_degree H d hd) (map Polynomial.C H)).charpoly

theorem outerHeightPolynomial_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℝ) (d : ℕ) (hd : H.totalDegree < d-1) :
    outerHeightPolynomial H d hd ≠ 0 := by
  intro h
  have hz : swapPolynomial 0 = (0 : Polynomial (Polynomial ℝ)) := map_zero _
  rw [outerHeightPolynomial, ← hz] at h
  exact (Matrix.charpoly_monic _).ne_zero (swapPolynomial_involutive.injective h)

theorem outerHeightPolynomial_at_max {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℝ) (d : ℕ) (hd : H.totalDegree < d-1)
    (U : ℝ) (hU : U ≠ 0) (a : κ → ℝ)
    (hm : IsLocalMax (fun x => eval x (outerObjective H d U)) a) :
    Polynomial.eval₂ (Polynomial.evalRingHom (eval a H)) U (outerHeightPolynomial H d hd) = 0 := by
  rw [outerHeightPolynomial, swapPolynomial_eval]
  have hmap (P : MvPolynomial κ ℝ) :
      eval₂ (Polynomial.evalRingHom U) a (map Polynomial.C P) = eval a P := by
    rw [eval₂_map]
    congr 1
    ext r
    simp [Polynomial.evalRingHom]
  rw [← hmap H]
  apply reductionMatrix_eval_charpoly_zero _ (by omega)
  intro i
  simp only [outerRelations,eval₂_add,eval₂_one,eval₂_mul,eval₂_C,hmap]
  have hval : (Polynomial.evalRingHom U) (Polynomial.C (1/(d:ℝ)) * Polynomial.X) = (1/(d:ℝ))*U := by
    rw [map_mul]
    simp [Polynomial.evalRingHom,Polynomial.eval₂RingHom]
  rw [hval]
  rw [outer_max_critical H d (by omega) U hU a hm]
  ring

end Vienna14
#print axioms Vienna14.outerHeightPolynomial_at_max
#print axioms Vienna14.outerHeightPolynomial_ne_zero
