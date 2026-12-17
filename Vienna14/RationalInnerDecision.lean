module
public import Vienna14.InnerExactDecision
public section
noncomputable section
namespace Vienna14
open Polynomial

def rationalLeadingCharpolyVariations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℚ)) : ℕ :=
  List.signVariations ((List.range (Fintype.card ι + 1)).reverse.map
    fun i => (M.charpoly.coeff i).leadingCoeff)

theorem leadingCharpolyVariations_rat_cast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℚ)) :
    leadingCharpolyVariations (M.map (Polynomial.mapRingHom (Rat.castHom ℝ))) =
      rationalLeadingCharpolyVariations M := by
  rw [leadingCharpolyVariations,rationalLeadingCharpolyVariations]
  apply List.signVariations_congr
  simp only [List.map_map]
  apply List.map_congr_left
  intro i hi
  change SignType.sign ((M.map (Polynomial.mapRingHom (Rat.castHom ℝ))).charpoly.coeff i).leadingCoeff = _
  rw [Matrix.charpoly_map,Polynomial.coeff_map]
  change SignType.sign (((M.charpoly.coeff i).map (Rat.castHom ℝ)).leadingCoeff) = _
  rw [leadingCoeff_map_of_injective (Rat.cast_injective (α := ℝ))]
  change SignType.sign (((M.charpoly.coeff i).leadingCoeff : ℚ) : ℝ) = _
  rcases lt_trichotomy (M.charpoly.coeff i).leadingCoeff 0 with h|h|h
  · have hh : (((M.charpoly.coeff i).leadingCoeff : ℚ) : ℝ) < 0 := by exact_mod_cast h
    simp [h,hh]
  · simp [h]
  · have hh : 0 < (((M.charpoly.coeff i).leadingCoeff : ℚ) : ℝ) := by exact_mod_cast h
    simp [h,hh]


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

theorem rationalInnerTraceMatrix_cast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℚ) (hP : P.totalDegree ≤ 4) (C₁ : ℚ) (power : ℕ) :
    (rationalInnerTraceMatrix P hP C₁ power).map (Polynomial.mapRingHom (Rat.castHom ℝ)) =
      innerSymbolicTraceMatrix (map (Rat.castHom ℝ) P)
        ((map_totalDegree_le_aux _ _).trans hP) (C₁:ℝ) power := by
  let f : Polynomial ℚ →+* Polynomial ℝ := Polynomial.mapRingHom (Rat.castHom ℝ)
  have hc₁ : f.comp (Polynomial.C : ℚ →+* Polynomial ℚ) = Polynomial.C.comp (Rat.castHom ℝ) := by
    apply RingHom.ext
    intro r
    exact Polynomial.map_C _
  have hc (A : MvPolynomial ι ℚ) :
      map f (map Polynomial.C A) = map Polynomial.C (map (Rat.castHom ℝ) A) := by
    simp only [MvPolynomial.map_map,hc₁]
  have hrels (i : ι) : map f
      (symbolicRelations (map Polynomial.C P) (Polynomial.C (-1 / 6) * Polynomial.X) i) =
      innerSymbolicRelations (map (Rat.castHom ℝ) P) i := by
    have hconst : f (Polynomial.C (-1 / 6) * Polynomial.X) = Polynomial.C (-1 / 6) * Polynomial.X := by
      change (Polynomial.C (-1 / 6) * Polynomial.X : Polynomial ℚ).map (Rat.castHom ℝ) = _
      norm_num
    rw [symbolicRelations,innerSymbolicRelations,symbolicRelations,map_mul,MvPolynomial.map_C,hconst,← pderiv_map,hc]
  have hw : map f (symbolicObjective (map Polynomial.C P) Polynomial.X (Polynomial.C C₁)) =
      innerSymbolicW (map (Rat.castHom ℝ) P) (C₁:ℝ) := by
    have hX : f Polynomial.X = Polynomial.X := Polynomial.map_X _
    have hC : f (Polynomial.C C₁) = Polynomial.C (C₁:ℝ) := Polynomial.map_C _
    simp [innerSymbolicW,symbolicObjective,hc,hX,hC]
  unfold rationalInnerTraceMatrix innerSymbolicTraceMatrix
  have hd' : (map (Rat.castHom ℝ) P).totalDegree ≤ 4 := (map_totalDegree_le_aux _ _).trans hP
  have hdeg (i : ι) :
      (map f (symbolicRelations (map Polynomial.C P) (Polynomial.C (-1 / 6) * Polynomial.X) i)).totalDegree < 5 := by
    rw [hrels]
    exact innerSymbolicRelations_degree _ hd' i
  rw [show Polynomial.mapRingHom (Rat.castHom ℝ) = f from rfl,
    reductionTraceMatrix_map _ _ _ _ hdeg,map_pow,hw]
  congr
  funext i
  exact hrels i


open MvPolynomial

def rationalLeadingCoefficientSignature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℚ)) : ℤ :=
  (rationalLeadingCharpolyVariations M : ℤ) - (rationalLeadingCharpolyVariations (-M) : ℤ)

theorem leadingCoefficientSignature_rat_cast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℚ)) :
    leadingCoefficientSignature (M.map (Polynomial.mapRingHom (Rat.castHom ℝ))) =
      rationalLeadingCoefficientSignature M := by
  have hn : (-M).map (Polynomial.mapRingHom (Rat.castHom ℝ)) =
      -(M.map (Polynomial.mapRingHom (Rat.castHom ℝ))) := by
    ext i j
    simp
  rw [leadingCoefficientSignature,rationalLeadingCoefficientSignature,← hn,
    leadingCharpolyVariations_rat_cast,leadingCharpolyVariations_rat_cast]

/-- The inner decision itself can be performed in rational arithmetic. The
feasibility quantifier remains over real points, as in the manuscript. -/
theorem exact_inner_rational_leading_sign_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℚ) (hdeg : P.totalDegree ≤ 4)
    (hP : Continuous (fun x : ι → ℝ => eval x (map (Rat.castHom ℝ) P)))
    (hn : ∀ x : ι → ℝ, 0 ≤ eval x (map (Rat.castHom ℝ) P)) (C₀ : ℝ) (C₁ : ℚ)
    (hC₀ : C₀ < (C₁ : ℝ)) (hC₁ : 0 ≤ (C₁ : ℝ))
    (hw : (∃ x : ι → ℝ, eval x (map (Rat.castHom ℝ) P) = 0) →
      ∃ x : ι → ℝ, eval x (map (Rat.castHom ℝ) P) = 0 ∧ sixthPenalty x ≤ C₀) :
    (∃ x : ι → ℝ, eval x (map (Rat.castHom ℝ) P) = 0) ↔
      0 < rationalLeadingCoefficientSignature (rationalInnerTraceMatrix P hdeg C₁ 2) +
        rationalLeadingCoefficientSignature (rationalInnerTraceMatrix P hdeg C₁ 1) := by
  rw [← leadingCoefficientSignature_rat_cast,← leadingCoefficientSignature_rat_cast,
    rationalInnerTraceMatrix_cast,rationalInnerTraceMatrix_cast]
  exact exact_inner_leading_sign_test _ _ hP hn C₀ C₁ hC₀ hC₁ hw


#print axioms exact_inner_rational_leading_sign_test
end Vienna14

