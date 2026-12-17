module
public import Vienna14.RoundedCellModels
public import Vienna14.FiniteIntegerGrid
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial

/-- Filter the rounded integer models by the exact Gram-determinant test. -/
def roundedIndependentModels (n e : ℕ) (p : ErrorCoord n e → ℚ[X]) (ell : ℕ)
    (brackets : Finset (ℚ × ℚ)) (G : (ErrorCoord n e → ℤ) → ℚ) :
    Finset (ErrorCoord n e → ℤ) :=
  (brackets.image (roundedRationalBracketModel p ell)).filter (fun v => G v ≠ 0)

theorem roundedIndependentModels_card (n e : ℕ) (p : ErrorCoord n e → ℚ[X]) (ell : ℕ)
    (brackets : Finset (ℚ × ℚ)) (G : (ErrorCoord n e → ℤ) → ℚ) :
    (roundedIndependentModels n e p ell brackets G).card ≤ brackets.card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

/-- If the supplied brackets hit every height-good decision cell and
their individual rounding margins are certified, then checking the
finite list of independent integer models is equivalent to checking
all error spaces. The exact real coordinate polynomials have been
presented by their rational coefficients. -/
theorem corrects_all_iff_rounded_models (n k e : ℕ) (hk : 0 < k)
    (p : ErrorCoord n e → ℚ[X]) (ell : ℕ) (hell : 0 < ell)
    (brackets : Finset (ℚ × ℚ)) (G : (ErrorCoord n e → ℤ) → ℚ)
    (hG : ∀ v, (G v : ℝ) = MvPolynomial.eval (fun i => (v i : ℝ)) (gramPolynomial n e))
    (hcovers : ∀ a ∈ decisionPositiveSet n k e (gramPolynomial n e),
      ∃ b ∈ brackets, JoinedIn (decisionPositiveSet n k e (gramPolynomial n e)) a
        (fun i => (roundedRationalBracketModel p ell b i : ℝ)/(ell:ℝ))) :
    (∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
      ∀ v ∈ roundedIndependentModels n e p ell brackets G,
        correctsCoordinates n k e (fun i => (v i : ℝ)) := by
  classical
  constructor
  · intro h v hv
    have hne : G v ≠ 0 := (Finset.mem_filter.mp hv).2
    apply h _ ((gramPolynomial_ne_zero_iff n e _).mp ?_)
    rw [← hG]
    exact_mod_cast hne
  · intro h a ha
    by_contra hbad
    obtain ⟨a',ha',hbad'⟩ := bad_model_hits_decisionPositiveSet n k e hk a ha hbad
    obtain ⟨b,hb,hjoin⟩ := hcovers a' ha'
    let v := roundedRationalBracketModel p ell b
    have hℓ : 0 < (ell:ℝ) := by exact_mod_cast hell
    let y (i : ErrorCoord n e) : ℝ := (v i:ℝ)/(ell:ℝ)
    have hy : LinearIndependent ℂ (coordinatesToErrors y) :=
      (gramPolynomial_ne_zero_iff n e _).mp
        (decisionPositiveSet_properties n k e (gramPolynomial n e) _ hjoin.target_mem).2.1
    have he : (fun i => (ell:ℝ)*y i) = fun i => (v i:ℝ) := by
      funext i
      unfold y
      field_simp
    have hvind : LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ))) := by
      rw [← he]
      have hne : ((ell:ℝ):ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
      have H := hy.units_smul (fun _ => Units.mk0 _ hne)
      have hF : ((fun _ : Fin e => Units.mk0 _ hne) • coordinatesToErrors y) =
          coordinatesToErrors (fun i => (ell:ℝ)*y i) := by
        funext r
        exact (coordinatesToErrors_scale (ell:ℝ) y r).symm
      exact hF ▸ H
    have hvG : G v ≠ 0 := by
      have hh := (gramPolynomial_ne_zero_iff n e _).mpr hvind
      rw [← hG] at hh
      exact_mod_cast hh
    have hv : v ∈ roundedIndependentModels n e p ell brackets G :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b,hb,rfl⟩,hvG⟩
    have hc := h v hv
    rw [← he, correctsCoordinates_scale_iff n k e (ell:ℝ) hℓ.ne'] at hc
    exact hbad' ((decisionPositiveSet_cell_invariant n k e hk (gramPolynomial n e) a' _ hjoin).mpr hc)

#print axioms corrects_all_iff_rounded_models
end Vienna14
