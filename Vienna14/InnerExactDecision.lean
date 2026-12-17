module
public import Vienna14.CriticalTraceCharacter
public import Vienna14.InnerCriticalEventual
public import Vienna14.SymbolicTraceMatrix
public import Vienna14.LeadingCharpolySigns
public import Vienna14.TraceMatrixSigns
public import Vienna14.TraceReductionMatrix
public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators

def coefficientSignature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℤ :=
  (M.charpoly.signVariations : ℤ) - ((-M).charpoly.signVariations : ℤ)

@[expose] def leadingCoefficientSignature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℝ)) : ℤ :=
  (leadingCharpolyVariations M : ℤ) - (leadingCharpolyVariations (-M) : ℤ)

theorem reductionTraceCoefficientSignature_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q)
    (W : MvPolynomial ι ℝ) :
    0 < coefficientSignature (reductionTraceMatrix q g hg (W^2)) +
          coefficientSignature (reductionTraceMatrix q g hg W) ↔
      ∃ x : ι → ℝ, (∀ i, x i^q = eval x (g i)) ∧ 0 < eval x W := by
  let A := PurePowerQuotient q g
  let B := purePowerBasis q g hg
  letI : Module.Finite ℝ A := Module.Finite.of_basis B
  letI : IsArtinianRing A := isArtinian_of_tower ℝ (inferInstance : IsArtinian ℝ A)
  letI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  obtain ⟨D⟩ := finite_real_algebra_has_trace_decomposition (A:=A)
  let j : MvPolynomial ι ℝ →ₐ[ℝ] A := Ideal.Quotient.mkₐ ℝ (purePowerIdeal q g)
  have hmat (V : MvPolynomial ι ℝ) :
      reductionTraceMatrix q g hg V = tracePairingMatrix B (j V) := by
    ext a b
    rw [tracePairingMatrix_apply]
    exact purePower_trace_pairing_matrix q g hg V a b
  have he (V : MvPolynomial ι ℝ) :
      coefficientSignature (reductionTraceMatrix q g hg V) = D.formSignature (j V) := by
    rw [hmat]
    exact D.tracePairingMatrix_signVariations B (j V)
  rw [he,he,map_pow,D.square_add_signature_positive_iff]
  exact purePower_real_character_positive_iff q g W

theorem leadingCoefficientSignature_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℝ)) :
    ∃ B : ℝ, ∀ T ≥ B, coefficientSignature (M.map (Polynomial.evalRingHom T)) =
      leadingCoefficientSignature M := by
  obtain ⟨B₁,h₁⟩ := matrix_charpoly_variations_eventually_eq_leading M
  obtain ⟨B₂,h₂⟩ := matrix_charpoly_variations_eventually_eq_leading (-M)
  refine ⟨max B₁ B₂, fun T hT => ?_⟩
  have hn : (-M).map (Polynomial.evalRingHom T) = -(M.map (Polynomial.evalRingHom T)) := by
    ext i j
    simp
  unfold coefficientSignature leadingCoefficientSignature
  rw [← hn, h₁ T ((le_max_left _ _).trans hT),h₂ T ((le_max_right _ _).trans hT)]

/-- The coefficient-only inner decision in the manuscript: the computed
signatures of the two symbolic trace matrices decide whether the nonnegative
quartic feasibility polynomial has a zero. -/
theorem exact_inner_leading_sign_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℝ) (hdeg : P.totalDegree ≤ 4)
    (hP : Continuous (fun x : ι → ℝ => eval x P)) (hn : ∀ x, 0 ≤ eval x P)
    (C₀ C₁ : ℝ) (hC₀ : C₀ < C₁) (hC₁ : 0 ≤ C₁)
    (hw : (∃ x, eval x P = 0) → ∃ x, eval x P = 0 ∧ sixthPenalty x ≤ C₀) :
    (∃ x, eval x P = 0) ↔
      0 < leadingCoefficientSignature (innerSymbolicTraceMatrix P hdeg C₁ 2) +
        leadingCoefficientSignature (innerSymbolicTraceMatrix P hdeg C₁ 1) := by
  obtain ⟨B₀,h₀⟩ := inner_critical_positive_eventually_iff P hP hn C₀ C₁ hC₀ hC₁ hw
  obtain ⟨B₂,h₂⟩ := leadingCoefficientSignature_tail (innerSymbolicTraceMatrix P hdeg C₁ 2)
  obtain ⟨B₁,h₁⟩ := leadingCoefficientSignature_tail (innerSymbolicTraceMatrix P hdeg C₁ 1)
  let T := max B₀ (max B₂ B₁)
  rw [← h₂ T ((le_max_left _ _).trans (le_max_right _ _)),
    ← h₁ T ((le_max_right _ _).trans (le_max_right _ _)),
    innerSymbolicTraceMatrix_eval,innerSymbolicTraceMatrix_eval,pow_one,
    reductionTraceCoefficientSignature_test]
  exact h₀ T (le_max_left _ _)

#print axioms exact_inner_leading_sign_test
end Vienna14

