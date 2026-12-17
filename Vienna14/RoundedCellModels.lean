module
public import Vienna14.RoundingCells
public import Vienna14.RoundingPolynomial
public import Vienna14.DecisionCells
import all Vienna14.DecisionCells
@[expose] public section
namespace Vienna14
open Polynomial

/-- Executable midpoint rounding. The ceiling implements the smaller
integer at a tie, with exact rational polynomial evaluation. -/
def roundedRationalBracketModel {κ : Type*} (p : κ → ℚ[X]) (ell : ℕ)
    (b : ℚ × ℚ) (i : κ) : ℤ :=
  ⌈(ell:ℚ)*(p i).eval ((b.1+b.2)/2) - (1/2:ℚ)⌉

theorem ceil_rat_agrees (z : ℚ) : ⌈(z:ℝ)⌉ = ⌈z⌉ := by
  apply le_antisymm
  · apply Int.ceil_le.mpr
    exact_mod_cast (Int.le_ceil z)
  · apply Int.ceil_le.mpr
    exact_mod_cast (Int.le_ceil (z:ℝ))

theorem roundedRationalBracketModel_eq {κ : Type*} (p : κ → ℚ[X]) (ell : ℕ)
    (b : ℚ × ℚ) (i : κ) :
    roundedRationalBracketModel p ell b i =
      nearestIntegerLowerTie ((ell:ℝ)*((p i).map (Rat.castHom ℝ)).eval (((b.1+b.2)/2 : ℚ):ℝ)) := by
  rw [roundedRationalBracketModel,nearestIntegerLowerTie]
  have hs : ((p i).map (Rat.castHom ℝ)).eval (((b.1+b.2)/2 : ℚ):ℝ) =
      (((p i).eval ((b.1+b.2)/2):ℚ):ℝ) := Polynomial.eval_map_apply (Rat.castHom ℝ) _
  rw [hs]
  have hc : ((ell:ℝ)*(((p i).eval ((b.1+b.2)/2):ℚ):ℝ)-(1/2:ℝ)) =
      (((ell:ℚ)*(p i).eval ((b.1+b.2)/2)-(1/2:ℚ):ℚ):ℝ) := by push_cast; norm_num
  rw [hc,ceil_rat_agrees]

theorem decisionCellPolynomial_zero_at_sphere (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ) (x : ErrorCoord n e → ℝ)
    (hx : (∑ i, x i^2) = 1) : MvPolynomial.eval x (decisionCellPolynomial n k e g) = 0 := by
  simp [decisionCellPolynomial,hx]

/-- A certified bracket for a height-good weighted root gives an integer
model in the same positive component after rescaling. -/
theorem rounded_rational_bracket_same_decision_cell (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ) (p : ErrorCoord n e → ℚ[X])
    (ell : ℕ) (hell : 0 < ell) (χ : ℝ[X]) (hχ : χ.Monic)
    (α η : ℝ) (hη : 0 < η) (hα : χ.eval α = 0) (b : ℚ × ℚ)
    (hb : α ∈ Set.Icc (b.1:ℝ) (b.2:ℝ))
    (hwidth :
      let A := 2+polynomialL1 χ
      let J := 1+∑ i, polynomialValueBound ((p i).map (Rat.castHom ℝ)).derivative A
      ((b.2:ℝ)-(b.1:ℝ)) ≤ (4*(ell:ℝ)*J)⁻¹ ∧ ((b.2:ℝ)-(b.1:ℝ)) ≤ 1)
    (hscale : let H := decisionCellPolynomial n k e g
      (H.totalDegree:ℝ)*modelPolynomialL1 H/(ell:ℝ) ≤ η/8)
    (hx : (fun i => ((p i).map (Rat.castHom ℝ)).eval α) ∈ decisionPositiveSet n k e g)
    (hheight : η/2 < MvPolynomial.eval (fun i => ((p i).map (Rat.castHom ℝ)).eval α)
      (decisionCellPolynomial n k e g)) :
    JoinedIn (decisionPositiveSet n k e g)
      (fun i => ((p i).map (Rat.castHom ℝ)).eval α)
      (fun i => (roundedRationalBracketModel p ell b i : ℝ)/(ell:ℝ)) := by
  classical
  let H := decisionCellPolynomial n k e g
  let A := 2+polynomialL1 χ
  let J := 1+∑ i, polynomialValueBound ((p i).map (Rat.castHom ℝ)).derivative A
  let a : ℝ := (((b.1+b.2)/2 : ℚ):ℝ)
  have hA : 0 ≤ A := by unfold A polynomialL1; positivity
  have hval (i : ErrorCoord n e) : 0 ≤ polynomialValueBound
      ((p i).map (Rat.castHom ℝ)).derivative A := by unfold polynomialValueBound; positivity
  have hJ : 0 < J := by
    unfold J
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hval i)]
  have hJ' (i : ErrorCoord n e) : polynomialValueBound
      ((p i).map (Rat.castHom ℝ)).derivative A ≤ J := by
    have hh := Finset.single_le_sum (fun i _ => hval i) (Finset.mem_univ i)
    unfold J
    linarith
  have hℓ : 0 < (ell:ℝ) := by exact_mod_cast hell
  have habswidth : |a-α| ≤ (b.2:ℝ)-(b.1:ℝ) := by
    have ha : a = ((b.1:ℝ)+(b.2:ℝ))/2 := by unfold a; push_cast; ring
    rw [ha,abs_le]
    exact ⟨by linarith [hb.1,hb.2],by linarith [hb.1,hb.2]⟩
  have hr : |α| ≤ A-1 := by
    have h := monic_root_abs_le χ hχ α hα
    unfold A
    linarith
  have ham : |a| ≤ A := by
    have h : |a| ≤ |a-α|+|α| := by
      calc
        |a| = |(a-α)+α| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    linarith [hwidth.2,habswidth]
  have hcoords (i : ErrorCoord n e) :
      |((p i).map (Rat.castHom ℝ)).eval α -
        (roundedRationalBracketModel p ell b i : ℝ)/(ell:ℝ)| ≤ 1/(ell:ℝ) := by
    rw [roundedRationalBracketModel_eq,abs_sub_comm]
    exact (round_polynomial_evaluation_bound _ A (ell:ℝ) J α a hℓ hJ
      (hJ' i) (by linarith) ham (habswidth.trans hwidth.1)).le
  apply rounded_point_stays_positive_cell H _ _ (1/(ell:ℝ)) (by positivity)
    (decisionCellPolynomial_zero_at_sphere n k e g) (decisionPositiveSet_properties n k e g _ hx).1
    hcoords
  have hm : (H.totalDegree:ℝ)*modelPolynomialL1 H*(1/(ell:ℝ)) ≤ η/8 := by
    rw [← div_eq_mul_one_div]
    exact hscale
  linarith only [hm,hheight,hη]

#print axioms rounded_rational_bracket_same_decision_cell
end Vienna14
