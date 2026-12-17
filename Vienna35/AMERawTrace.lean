module
public import Vienna35.AMEOperatorData

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
local instance (priority := 10000) instLocalAMERawTraceFin {n : ℕ} : DecidableEq (Fin n) := Classical.decEq _
local instance (priority := 10000) instLocalAMERawTraceReplica {s : ℕ} : DecidableEq (Fin s × Bool) := Classical.decEq _

theorem AMEtrace_formula (n d s : ℕ) :
    AMEtrace n d s =
      (((localDim n d / (cutCount n * (localDim n d - 1))) : ℝ) : ℂ) ^ s *
        ((((2*s).factorial : ℕ) : ℂ)⁻¹ * AMEnumeration n d s) := by
  have h := trace_normalized_disjoint_blocks (S := Fin n) (A := Fin d) s
    (cutCount n : ℂ) (localDim n d : ℂ) (fun j => (j,false)) (fun j => (j,true))
    (actual_replica_count s) (fun (T : halfCuts n) i => i ∈ T.1)
  have e : ((localDim n d / (cutCount n * (localDim n d - 1)) : ℝ) : ℂ) =
      (localDim n d : ℂ) / ((cutCount n : ℂ) * ((localDim n d : ℂ) - 1)) := by push_cast; rfl
  rw [← e] at h
  exact h

#print axioms Vienna35.AMEtrace_formula
end
end Vienna35
