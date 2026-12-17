module
public import Vienna35.ThirteenRankRowEnsembles
public import Vienna35.ThirteenFactorization

@[expose] public section
namespace Vienna35.Thirteen

/-- The manuscript's exact cutoff after certifying the actual cut list.
Only small prime-power mother constructions are external to this assembly. -/
theorem ame13_range_of_actual_cuts_and_small_mothers (hc : AllCutCertificates)
    (hexc : ∀ p e : ℕ, p.Prime → 0 < e → ¬ smallFactor p e → p^e < 13 →
      ∃ v : Config 14 (p^e) → ℂ, AME v) {d : ℕ} (hd : 139 ≤ d) :
    ∃ v : Config 13 d → ℂ, AME v :=
  range13_of_mothers_and_rank_rows hd
    (largeMother_of_smallExceptions d hexc) (actual_rankRow_ensembles hc)

#print axioms ame13_range_of_actual_cuts_and_small_mothers
end Vienna35.Thirteen
