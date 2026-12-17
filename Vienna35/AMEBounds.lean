module
public import Vienna35.AMEFiniteCriterion
public import Vienna35.AMEMomentFormula
public import Vienna35.AMETraceLower
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace Vienna35
noncomputable section
open MeasureTheory Set Metric
open scoped BigOperators Classical Matrix ComplexOrder MatrixOrder
local instance (priority := 10000) instLocalAMEBoundsFin {n : ℕ} : DecidableEq (Fin n) := Classical.decEq _
local instance (priority := 10000) instLocalAMEBoundsReplica {s : ℕ} : DecidableEq (Fin s × Bool) := Classical.decEq _
local instance {X : Type*} [Fintype X] : InnerProductSpace ℝ (EuclideanSpace ℂ X) := InnerProductSpace.complexToReal

theorem normalized_sphere_has_point {n d : ℕ} (hd : 2 ≤ d) :
    Nonempty (UnitVectors (Config n d)) := by
  let j : Config n d := fun _ => ⟨0, by omega⟩
  let v : EuclideanSpace ℂ (Config n d) := EuclideanSpace.single j 1
  exact ⟨⟨v, by simp [v, Metric.mem_sphere, dist_zero_right]⟩⟩

theorem continuous_sphere_witness (n d : ℕ) :
    Continuous (fun v : UnitVectors (Config n d) => witness (fun x => v.val x)) := by
  unfold witness swapExpectation
  have hc (x : Config n d) : Continuous (fun v : UnitVectors (Config n d) => v.val x) :=
    Continuous.comp (PiLp.continuous_apply (p := 2) (β := fun _ : Config n d => ℂ) x) continuous_subtype_val
  fun_prop

theorem AMEtrace_le_of_witness_max {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (s : ℕ)
    {m : ℝ} (hm : 0 ≤ m)
    (hmax : ∀ v : Config n d → ℂ, IsUnitState v → witness v ≤ m) :
    (AMEtrace n d s).re ≤ (((d^n : ℕ) : ℝ) + 2*s)^ (d^n : ℕ) * m^s := by
  let v₀ := Classical.choice (normalized_sphere_has_point (n := n) hd)
  let B : ℕ := (d^n+2*s-1).choose (d^n-1)
  letI : Nonempty (Config n d) := ⟨fun _ => ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩⟩
  let μ : Measure (UnitVectors (Config n d)) := uniformSphere
  letI : IsProbabilityMeasure μ := ⟨uniformSphere_univ⟩
  have him := AME_haar_moment_formula hn hd s v₀
  rw [mul_assoc, ← AMEtrace_formula, integral_complex_ofReal] at him
  change (((∫ v : UnitVectors (Config n d), (witness (fun x => v.val x)^s : ℝ) ∂μ) : ℝ) : ℂ) =
      (B : ℂ)⁻¹ * AMEtrace n d s at him
  have hB : 0 < B := Nat.choose_pos (by omega)
  have he : (AMEtrace n d s).re =
      (B : ℝ) * ∫ v : UnitVectors (Config n d), witness (fun x => v.val x)^s ∂μ := by
    have hc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have heq := congrArg ((B : ℂ) * ·) him
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at heq
    rw [← heq]
    simp
  letI : CompactSpace (UnitVectors (Config n d)) := isCompact_iff_compactSpace.mp
    (isCompact_sphere (0 : EuclideanSpace ℂ (Config n d)) 1)
  have hb : (∫ v : UnitVectors (Config n d), witness (fun x => v.val x)^s ∂μ) ≤ m^s := by
    have hc := (continuous_sphere_witness n d).pow s
    have hi := integral_mono (μ := μ) (hc.integrable_of_hasCompactSupport ((isClosed_tsupport _).isCompact)) (integrable_const (μ := μ) (m^s))
      (fun v => pow_le_pow_left₀ (witness_nonneg hn hd (sphereUnitState v)) (hmax _ (sphereUnitState v)) _)
    simpa using hi
  have hBbound : B ≤ (d^n+2*s)^ (d^n : ℕ) :=
    (Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  rw [he]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hBbound) (by positivity))

#print axioms Vienna35.AMEtrace_le_of_witness_max
end
end Vienna35
