module
public import Vienna35.AMERawTrace

@[expose] public section
namespace Vienna35
noncomputable section
open MeasureTheory
open scoped BigOperators Classical
local instance (priority := 10000) instLocalAMEMomentFormulaFin {n : ℕ} : DecidableEq (Fin n) := Classical.decEq _
local instance (priority := 10000) instLocalAMEMomentFormulaReplica {s : ℕ} : DecidableEq (Fin s × Bool) := Classical.decEq _
set_option maxHeartbeats 400000
local instance {X : Type*} [Fintype X] : InnerProductSpace ℝ (EuclideanSpace ℂ X) := InnerProductSpace.complexToReal

theorem sphereUnitState {n d : ℕ} (v : UnitVectors (Config n d)) :
    IsUnitState (fun x => v.val x) := by
  have hv : ‖v.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using v.property
  have h := EuclideanSpace.norm_sq_eq v.val
  unfold IsUnitState
  rw [hv, one_pow] at h
  have hs : (∑ x, Complex.normSq (v.val x)) = 1 := by
    simpa [Complex.sq_norm] using h.symm
  exact (sum_fintype_irrel _ _ (fun x => Complex.normSq (v.val x))).trans hs

theorem AME_haar_moment_formula {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (s : ℕ)
    (v₀ : UnitVectors (Config n d)) :
    (∫ v : UnitVectors (Config n d), ((witness (fun x => v.val x) ^ s : ℝ) : ℂ)
      ∂(uniformSphere : Measure (UnitVectors (Config n d)))) =
    (((d^n+2*s-1).choose (d^n-1) : ℕ) : ℂ)⁻¹ *
      (((localDim n d / (cutCount n * (localDim n d - 1))) : ℝ) : ℂ) ^ s *
        ((((2*s).factorial : ℕ) : ℂ)⁻¹ * AMEnumeration n d s) := by
  let e := replicaCoordinates (I := Replica s) (S := Fin n) (A := Fin d)
  let M := AMEoperator n d s
  let H := M.submatrix e e
  letI : Nonempty (Config n d) := ⟨fun _ => ⟨0, by omega⟩⟩
  let μ : Measure (UnitVectors (Config n d)) := uniformSphere
  letI : IsProbabilityMeasure μ := ⟨uniformSphere_univ⟩
  letI : IsFiniteMeasure μ := inferInstance
  have hD : 0 < Fintype.card (Fin n → Fin d) := by simp; positivity
  calc
    _ = (haarMoment (X := Config n d) (I := Replica s) * H).trace := by
      change _ = (sphereMoment μ * H).trace
      rw [trace_sphereMoment_mul μ H]
      apply integral_congr_ae
      filter_upwards [] with v
      have hi := replica_integrand_eq_pow (S := Fin n) (A := Fin d) s
        (((localDim n d / (cutCount n * (localDim n d - 1))) : ℝ) : ℂ)
        (cutCount n : ℂ) (fun (T : halfCuts n) i => i ∈ T.1) (fun x => v.val x)
      rw [normalized_pair_witness_enum hn hd _ (sphereUnitState v) _] at hi
      rw [Complex.ofReal_pow, ← hi]
      symm
      exact expectation_reindex e M (fun w => ∏ i : Replica s, v.val (fun j => w j i))
    _ = _ := by
      let P : Matrix (Fin n → Replica s → Fin d) (Fin n → Replica s → Fin d) ℂ := symmetricMatrix
      let B : ℕ := (d^n+2*s-1).choose (d^n-1)
      have hP : haarMoment (X := Config n d) (I := Replica s) =
          (B : ℂ)⁻¹ • P.submatrix e e := by
        have h := haarMoment_eq_binomial_sitewise (S := Fin n) (A := Fin d) (I := Replica s) v₀ hD
        rw [show Fintype.card (Fin n → Fin d) = d^n by simp, actual_replica_count] at h
        exact h
      have hT : (P * M).trace =
          (((localDim n d / (cutCount n * (localDim n d - 1))) : ℝ) : ℂ) ^ s *
          ((((2*s).factorial : ℕ) : ℂ)⁻¹ * AMEnumeration n d s) := by
        exact AMEtrace_formula n d s
      rw [hP, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      change (B : ℂ)⁻¹ * (P.submatrix e e * M.submatrix e e).trace = _
      rw [trace_reindexed_mul e P M, hT, mul_assoc]

#print axioms Vienna35.AME_haar_moment_formula
end
end Vienna35
