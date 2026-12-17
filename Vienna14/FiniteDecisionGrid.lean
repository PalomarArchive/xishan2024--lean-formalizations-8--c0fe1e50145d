module
public import Vienna14.DecisionBadModels
public import Vienna14.CellHeightRoot
public import Vienna14.OuterCriticalGrid
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
theorem decisionCellClosure_unitCube (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ)
    (a b : ErrorCoord n e → ℝ)
    (hb : b ∈ closure (pathComponentIn (decisionPositiveSet n k e g) a)) (i : ErrorCoord n e) :
    |b i| ≤ 1 := by
  apply closure_minimal _ (isClosed_le ((continuous_apply i).abs) continuous_const) hb
  intro x hx
  change |x i| ≤ 1
  have hn := (decisionPositiveSet_properties n k e g x (pathComponentIn_subset hx)).1
  have hs := (Finset.single_le_sum (f := fun j => x j^2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)).trans_lt hn
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x i + 1),sq_nonneg (x i - 1)]

/-- One explicitly defined, finite Cartesian grid of algebraic critical
coordinate values meets every positive model component. This analytic
sampling theorem does not claim a Sturm implementation. -/
theorem finite_grid_meets_each_decision_cell (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ) :
    ∃ L : Set (ErrorCoord n e → ℝ), L.Finite ∧
      ∀ a ∈ decisionPositiveSet n k e g, ∃ b ∈ L, JoinedIn (decisionPositiveSet n k e g) a b := by
  classical
  let H := decisionCellPolynomial n k e g
  let d := 2*(H.totalDegree+1)
  have hd : H.totalDegree < d-1 := by dsimp [d]; omega
  let A := outerHeightPolynomial H d hd
  obtain ⟨η,hη,hlo⟩ := heightRoot_uniform_positive_bound A (outerHeightPolynomial_ne_zero H d hd)
  let B : ℝ := (Fintype.card (ErrorCoord n e) : ℝ)*((d:ℝ)+1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let U := 2*B/η+1
  have hU : 0 < U := by dsimp [U]; positivity
  have hsmall : 2*(B/U) < η := by
    rw [← mul_div_assoc, div_lt_iff₀ hU]
    dsimp [U]
    rw [mul_add, mul_one, mul_comm η (2*B/η),div_mul_cancel₀ _ hη.ne']
    linarith
  let L := criticalCoordinateGrid H d hd U
  refine ⟨L,criticalCoordinateGrid_finite H d hd U,?_⟩
  intro a ha
  let D := pathComponentIn (decisionPositiveSet n k e g) a
  let K := closure D
  have hK := decisionCellClosure_compact n k e g a
  have hD := (decisionPositiveSet_open n k e g).pathComponentIn a
  have haK : a ∈ K := subset_closure (mem_pathComponentIn_self ha)
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨a,haK⟩ (mvPolynomial_real_eval_continuous H).continuousOn
  have hmax' (x : ErrorCoord n e → ℝ) (hx : x ∈ K) : eval x H ≤ eval z H := hmax hx
  have hzpos : 0 < eval z H := (show 0 < eval a H from ha).trans_le (hmax' a haK)
  have hboundary (x : ErrorCoord n e → ℝ) (hx : x ∈ K) (hx' : x ∉ D) : eval x H ≤ 0 :=
    decisionCellClosure_boundary n k e g a x hx hx'
  have hzroot := compact_cell_height_root H d hd K D hK hD subset_closure hboundary z hz hzpos hmax'
  have hB' (x : ErrorCoord n e → ℝ) (hx : x ∈ K) : |eval x (outerPerturbation d)| ≤ B :=
    outerPerturbation_bound _ _ (decisionCellClosure_unitCube n k e g a x hx)
  obtain ⟨b,hbK,hbD,hb,hbm⟩ := perturbed_maximum_inside K hK D
    (fun x => eval x H) (fun x => eval x (outerPerturbation d))
    (mvPolynomial_real_eval_continuous H).continuousOn
    (mvPolynomial_real_eval_continuous _).continuousOn hboundary B hB' U hU z hz
    (hsmall.trans_le (hlo _ hzpos hzroot))
  refine ⟨b, outer_max_mem_criticalCoordinateGrid H d hd U hU.ne' b ?_, hbD⟩
  apply Filter.Eventually.mono (hD.mem_nhds hbD)
  intro x hx
  simp only [eval_outerObjective]
  exact hbm x (subset_closure hx)

/-- An exact finite reduction for the KL-universality decision. The
finite grid is built from real roots, not a formalized executable isolator. -/
theorem corrects_all_iff_finite_grid (n k e : ℕ) (hk : 0 < k) :
    ∃ L : Set (ErrorCoord n e → ℝ), L.Finite ∧
      ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
      (∀ a ∈ L, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a)) := by
  obtain ⟨L,hL,hgrid⟩ := finite_grid_meets_each_decision_cell n k e (gramPolynomial n e)
  refine ⟨L,hL, ⟨fun h a _ => h a,?_⟩⟩
  intro h a ha
  by_contra hb
  obtain ⟨a',ha',hb'⟩ := bad_model_hits_decisionPositiveSet n k e hk a ha hb
  obtain ⟨b,hbL,hab⟩ := hgrid a' ha'
  have hpos : b ∈ decisionPositiveSet n k e (gramPolynomial n e) := hab.target_mem
  have hli := (gramPolynomial_ne_zero_iff n e b).mp
    (decisionPositiveSet_properties n k e (gramPolynomial n e) b hpos).2.1
  exact hb' ((decisionPositiveSet_cell_invariant n k e hk _ a' b hab).mpr (h b hbL hli))

end Vienna14
#print axioms Vienna14.corrects_all_iff_finite_grid

