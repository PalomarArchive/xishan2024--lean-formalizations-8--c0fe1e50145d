module
public import Vienna14.RationalOuterData
public import Vienna14.FiniteIntegerGrid
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
noncomputable section

theorem swapPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : R[X][X]) :
    (swapPolynomial P).map (Polynomial.mapRingHom f) =
      swapPolynomial (P.map (Polynomial.mapRingHom f)) := by
  let F := Polynomial.mapRingHom f
  let FF := Polynomial.mapRingHom F
  change FF (swapPolynomial P) = swapPolynomial (FF P)
  have hm : FF.comp swapPolynomial = swapPolynomial.comp FF := by
    apply Polynomial.ringHom_ext
    · have hh : FF.comp (polynomialInnerToOuter : R[X] →+* R[X][X]) =
          (polynomialInnerToOuter : S[X] →+* S[X][X]).comp F := by
        apply Polynomial.ringHom_ext <;> simp [FF,F,polynomialInnerToOuter,Polynomial.eval₂RingHom]
      intro a
      change FF (swapPolynomial (Polynomial.C a)) = swapPolynomial (FF (Polynomial.C a))
      rw [show FF (Polynomial.C a) = Polynomial.C (F a) from Polynomial.map_C _]
      simpa [swapPolynomial,Polynomial.eval₂RingHom] using congrFun (congrArg DFunLike.coe hh) a
    · simp [FF,F,swapPolynomial,Polynomial.eval₂RingHom]
  exact congrFun (congrArg DFunLike.coe hm) P

def ratOuterHeightPolynomial {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℚ) (d : ℕ) (hd : H.totalDegree < d-1) : ℚ[X][X] :=
  swapPolynomial (ratOuterMultiplicationMatrix H H d hd).charpoly

theorem ratOuterHeightPolynomial_cast {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℚ) (d : ℕ) (hd : H.totalDegree < d-1)
    (hreal : (MvPolynomial.map (Rat.castHom ℝ) H).totalDegree < d-1) :
    (ratOuterHeightPolynomial H d hd).map (Polynomial.mapRingHom (Rat.castHom ℝ)) =
      outerHeightPolynomial (MvPolynomial.map (Rat.castHom ℝ) H) d hreal := by
  unfold ratOuterHeightPolynomial outerHeightPolynomial
  rw [swapPolynomial_map,← Matrix.charpoly_map,ratOuterMultiplicationMatrix_cast _ _ _ _ hreal]

def polynomialDenominator (p : ℚ[X]) : ℕ :=
  coordinatesDenominator (fun i : Fin (p.natDegree+1) => p.coeff i.val)

def integerClearedPolynomial (p : ℚ[X]) : ℤ[X] :=
  ∑ i : Fin (p.natDegree+1), Polynomial.monomial i.val
    (clearCoordinateDenominators (fun j : Fin (p.natDegree+1) => p.coeff j.val) i)

theorem integerClearedPolynomial_cast (p : ℚ[X]) :
    (integerClearedPolynomial p).map (Int.castRingHom ℝ) =
      Polynomial.C (polynomialDenominator p:ℝ) * p.map (Rat.castHom ℝ) := by
  classical
  unfold integerClearedPolynomial
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_map,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_map]
  by_cases hj : j < p.natDegree+1
  · let i : Fin (p.natDegree+1) := ⟨j,hj⟩
    rw [Finset.sum_eq_single i]
    · rw [show j = i.val from rfl,Polynomial.coeff_monomial,if_pos rfl]
      change (clearCoordinateDenominators (fun k : Fin (p.natDegree+1) => p.coeff k.val) i : ℝ) = _
      exact clearCoordinateDenominators_eq (fun k : Fin (p.natDegree+1) => p.coeff k.val) i
    · intro k _ hki
      have hh : k.val ≠ j := fun h => hki (Fin.ext h)
      rw [Polynomial.coeff_monomial]
      simp [hh]
    · simp
  · have hp : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [hp,map_zero,mul_zero]
    have hh : ∑ i : Fin (p.natDegree+1), (Polynomial.monomial i.val
        (clearCoordinateDenominators (fun k : Fin (p.natDegree+1) => p.coeff k.val) i)).coeff j = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [Polynomial.coeff_monomial]
      have hne : i.val ≠ j := by have := i.isLt; omega
      simp [hne]
    rw [hh,map_zero]

theorem outerHeightIntegerData {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℚ) (d : ℕ) (hd : H.totalDegree < d-1)
    (hreal : (MvPolynomial.map (Rat.castHom ℝ) H).totalDegree < d-1) :
    ∃ (p : ℤ[X]) (den : ℕ), p ≠ 0 ∧ 0 < den ∧ p.map (Int.castRingHom ℝ) =
      Polynomial.C (den:ℝ) *
        (outerHeightPolynomial (MvPolynomial.map (Rat.castHom ℝ) H) d hreal).leadingCoeff := by
  let A := ratOuterHeightPolynomial H d hd
  let L := A.leadingCoeff
  let f := Rat.castHom ℝ
  let F := Polynomial.mapRingHom f
  have hc := ratOuterHeightPolynomial_cast H d hd hreal
  have hinj : Function.Injective F := Polynomial.map_injective f f.injective
  have hL (H' : Polynomial (Polynomial ℝ)) (he : A.map F = H') :
      L.map f = H'.leadingCoeff := by
    rw [← he, Polynomial.leadingCoeff_map_of_injective hinj]
    rfl
  refine ⟨integerClearedPolynomial L,polynomialDenominator L,?_,
    coordinatesDenominator_pos _,?_⟩
  · intro hz
    have hp := coordinatesDenominator_pos (fun i : Fin (L.natDegree+1) => L.coeff i.val)
    have hden : (polynomialDenominator L:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hne := outerHeightPolynomial_ne_zero (MvPolynomial.map f H) d hreal
    have H0 := integerClearedPolynomial_cast L
    rw [hz,Polynomial.map_zero,hL _ hc] at H0
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hden) (Polynomial.leadingCoeff_ne_zero.mpr hne)) H0.symm
  · rw [integerClearedPolynomial_cast,hL _ hc]

#print axioms outerHeightIntegerData
end
end Vienna14
