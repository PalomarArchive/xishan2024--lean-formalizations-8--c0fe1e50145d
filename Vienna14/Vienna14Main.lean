module
public import Vienna14.ManuscriptExplicitSize
@[expose] public section
namespace Vienna14
noncomputable section

/-- Main Vienna #14 theorem, including a parameter-only bound on the
original rounded list and a witness for each zero factor. -/
theorem vienna14_exact_worst_case {n e : ℕ} (hn : 0 < n) (he : e ≤ n*n) :
    let k := blockCeil n (e*e+1)
    let δ := (e*e+1)*k-n
    let b := min k δ
    if e < n then
      if k ≤ 2 ∨ b*(2*δ-b) ≤ e*e then
        ExactDimensionalGuarantee n e k
      else
        ∃ L : Finset (ErrorCoord n e → ℤ),
          L.card ≤ (3+4*e+8*(4*(2*n*k)+7)*5^(2*n*k))^(2*e*n^2) ∧
          ExactDimensionalGuarantee n e (k-1 + ∏ v ∈ L, binaryCodeFactor n k e v) ∧
          ∀ v ∈ L, binaryCodeFactor n k e v = 0 →
            LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ))) ∧
            ∀ j (X : Frame n j), Isometry X →
              Corrects X (Submodule.span ℂ (Set.range (coordinatesToErrors (fun i => (v i:ℝ))))) →
              j ≤ k-1
    else ExactDimensionalGuarantee n e 1 := by
  intro k δ b
  split
  · rename_i hen
    split
    · rename_i hdir
      exact manuscript_direct_exact hen hdir
    · rename_i hh
      have hlarge : 2 < k := by omega
      obtain ⟨L,hL,hguarantee,hzero⟩ := manuscript_fallback_binary_exact hen hlarge
      exact ⟨L,hL.trans (manuscript_model_bound_explicit n k e),hguarantee,hzero⟩
  · rename_i hne
    exact manuscript_many_error_exact hn (by omega) he

#print axioms vienna14_exact_worst_case
end
end Vienna14
