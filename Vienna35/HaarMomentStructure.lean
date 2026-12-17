module
public import Vienna35.SphereHaar
public import Vienna35.TensorMoment
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
namespace Vienna35
noncomputable section
open Set Metric MeasureTheory
open scoped BigOperators Classical

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]

abbrev UnitVectors (X : Type*) [Fintype X] :=
  sphere (0 : EuclideanSpace ℂ X) 1

/-- Matrix entries of the pure symmetric tensor rank-one operator. -/
def sphereTensorEntry (v : UnitVectors X) (x y : I → X) : ℂ :=
  (∏ i, v.val (x i)) * star (∏ i, v.val (y i))

def sphereMoment (μ : Measure (UnitVectors X)) : Matrix (I → X) (I → X) ℂ :=
  fun x y => ∫ v, sphereTensorEntry v x y ∂μ

theorem sphereTensorEntry_continuous (x y : I → X) :
    Continuous (fun v : UnitVectors X => sphereTensorEntry v x y) := by
  unfold sphereTensorEntry
  fun_prop

theorem sphereTensorEntry_integrable (μ : Measure (UnitVectors X)) [IsFiniteMeasure μ]
    (x y : I → X) : Integrable (fun v => sphereTensorEntry v x y) μ := by
  letI : CompactSpace (UnitVectors X) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℂ X) 1)
  exact (sphereTensorEntry_continuous x y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem sum_sphereTensorEntry_diag (v : UnitVectors X) :
    ∑ x : I → X, sphereTensorEntry v x x = 1 := by
  have hn : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hv : (∑ j : X, (v.val j : ℂ) * star (v.val j)) = 1 := by
    calc
      _ = (((∑ j : X, ‖v.val j‖ ^ 2) : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro j _
        rw [← Complex.ofReal_pow]
        exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.sq_norm _).symm)
      _ = _ := by rw [← EuclideanSpace.norm_sq_eq, hn, one_pow]; simp
  simp only [sphereTensorEntry, star_prod, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun (_ : I) (j : X) => v.val j * star (v.val j)), hv,
    Finset.prod_const_one]

/-- Every sphere moment has trace one for a probability law. -/
theorem trace_sphereMoment (μ : Measure (UnitVectors X)) [IsProbabilityMeasure μ] :
    (sphereMoment (I := I) μ).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, sphereMoment]
  rw [← integral_finsetSum _ (fun x _ => sphereTensorEntry_integrable μ x x)]
  simp_rw [sum_sphereTensorEntry_diag]
  simp

theorem sphereMoment_reindex_left (μ : Measure (UnitVectors X)) (p : Equiv.Perm I)
    (x y : I → X) :
    sphereMoment μ (x ∘ p) y = sphereMoment μ x y := by
  unfold sphereMoment sphereTensorEntry
  congr 1
  funext v
  rw [show (∏ i, v.val ((x ∘ p) i)) = ∏ i, v.val (x i) from Equiv.prod_comp p (fun i => v.val (x i))]

theorem sphereMoment_reindex_right (μ : Measure (UnitVectors X)) (p : Equiv.Perm I)
    (x y : I → X) :
    sphereMoment μ x (y ∘ p) = sphereMoment μ x y := by
  unfold sphereMoment sphereTensorEntry
  congr 1
  funext v
  rw [show (∏ i, v.val ((y ∘ p) i)) = ∏ i, v.val (y i) from Equiv.prod_comp p (fun i => v.val (y i))]

/-- Averaging the trace reduces exactly to the integral of the
finite-coordinate pure tensor expectation, before any Haar identity. -/
theorem trace_sphereMoment_mul (μ : Measure (UnitVectors X)) [IsFiniteMeasure μ]
    (H : Matrix (I → X) (I → X) ℂ) :
    (sphereMoment μ * H).trace =
      ∫ v, matrixExpectation H (fun x => ∏ i, v.val (x i)) ∂μ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sphereMoment]
  simp_rw [← integral_mul_const]
  let f (x y : I → X) (v : UnitVectors X) : ℂ := sphereTensorEntry v x y * H y x
  have hInt (x y : I → X) : Integrable (f x y) μ :=
    (sphereTensorEntry_integrable μ x y).mul_const _
  change (∑ x, ∑ y, ∫ v, f x y v ∂μ) = _
  calc
    _ = ∑ x, ∫ v, ∑ y, f x y v ∂μ := by
      apply Finset.sum_congr rfl
      intro x _
      exact (integral_finsetSum Finset.univ (fun y _ => hInt x y)).symm
    _ = ∫ v, ∑ x, ∑ y, f x y v ∂μ :=
      (integral_finsetSum Finset.univ (fun x _ =>
        integrable_finsetSum Finset.univ (fun y _ => hInt x y))).symm
    _ = _ := by
      congr 1
      funext v
      simp only [matrixExpectation, Matrix.mulVec, dotProduct, Finset.mul_sum, f, sphereTensorEntry]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      ring

#print axioms Vienna35.trace_sphereMoment_mul
#print axioms Vienna35.trace_sphereMoment
#print axioms Vienna35.sphereMoment_reindex_left
end
end Vienna35
