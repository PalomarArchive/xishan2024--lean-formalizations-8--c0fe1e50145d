module
public import Vienna35.FifteenFactorEnsembles
public import Vienna35.FifteenPureAME
public import Vienna35.FifteenSmallExceptions

@[expose] public section
namespace Vienna35.Fifteen

theorem ame15_range_after_smallMothers {d : Nat} (hd : 26671 ≤ d)
    (m9 : ∃ v : Config 16 9 → ℂ, AME v)
    (m11 : ∃ v : Config 16 11 → ℂ, AME v)
    (m13 : ∃ v : Config 16 13 → ℂ, AME v) :
    ∃ v : Config 15 d → ℂ, AME v :=
  range15_of_three_mother_exceptions hd ame15_at_7 ame15_at_8 m9 m11 m13 actual_rankRow_ensembles

#print axioms Vienna35.Fifteen.ame15_range_after_smallMothers
end Vienna35.Fifteen
