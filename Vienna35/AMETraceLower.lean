module
public import Vienna35.AMEOperatorData
public import Vienna35.OperatorOrder

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical Matrix ComplexOrder MatrixOrder
local instance (priority := 10000) instLocalAMETraceLowerFin {n : ℕ} : DecidableEq (Fin n) := Classical.decEq _
local instance (priority := 10000) instLocalAMETraceLowerReplica {s : ℕ} : DecidableEq (Fin s × Bool) := Classical.decEq _

theorem AMEtrace_ge_of_ame {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (s : ℕ)
    {v : Config n d → ℂ} (h : AME v) : 1 ≤ (AMEtrace n d s).re := by
  let e := replicaCoordinates (I := Replica s) (S := Fin n) (A := Fin d)
  let M := AMEoperator n d s
  let H := M.submatrix e e
  let w : (Replica s → Config n d) → ℂ := fun x => ∏ i, v (x i)
  have hM : M.PosSemidef := by
    rw [← Matrix.posSemidef_submatrix_equiv (pairCoordinates (S := Fin n) (A := Fin d) s).symm]
    unfold M AMEoperator
    rw [normalized_disjoint_blocks_eq_tensor_power (S := Fin n) (A := Fin d) (Cut := halfCuts n)]
    exact tensorMatrix_psd _ (fun _ => normalized_twoCopy_psd hn hd)
  have hH : H.PosSemidef := (Matrix.posSemidef_submatrix_equiv e).2 hM
  have hf : replicaProjector.mulVec w = w := funext (replicaProjector_apply_pure v)
  have hw : ∑ x, star (w x) * w x = 1 := by
    simp only [w, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Replica s) (j : Config n d) => star (v j) * v j)]
    have hs : ∑ x, star (v x) * v x = 1 := by
      change ∑ x, (starRingEnd ℂ) (v x) * v x = 1
      simp_rw [← Complex.normSq_eq_conj_mul_self]
      have hs : (∑ x, Complex.normSq (v x)) = 1 :=
        (sum_fintype_irrel _ _ (fun x => Complex.normSq (v x))).trans h.1
      exact_mod_cast hs
    simp only [hs, Finset.prod_const_one]
  have ht := trace_dominates_fixed_expectation replicaProjector H
    replicaProjector_hermitian replicaProjector_idempotent hH w hf hw
  rw [← sitewise_projector_in_replica_coordinates (S := Fin n) (A := Fin d)
    (I := Replica s)] at ht
  change _ ≤ (((symmetricMatrix : Matrix (Fin n → Replica s → Fin d) (Fin n → Replica s → Fin d) ℂ).submatrix e e * H).trace).re at ht
  unfold H at ht
  rw [trace_reindexed_mul] at ht
  have hE : matrixExpectation H w = 1 := by
    rw [show w = (fun u : Fin n → Replica s → Fin d => ∏ i : Replica s, v (fun j => u j i)) ∘ e by rfl]
    unfold H
    rw [expectation_reindex]
    unfold M AMEoperator
    rw [replica_integrand_eq_pow (S := Fin n) (A := Fin d) (Cut := halfCuts n), normalized_pair_witness_enum hn hd v h.1 _,
      (witness_eq_one_iff hn hd h.1).mpr h]
    simp
  rw [hE, Complex.one_re] at ht
  exact ht

#print axioms Vienna35.AMEtrace_ge_of_ame
end
end Vienna35
