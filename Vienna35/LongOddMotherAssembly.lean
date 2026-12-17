module
public import Vienna35.LongOddMotherLength
public import Vienna35.GeneralOddAssembly
public import Vienna35.FifteenRangeClosure

@[expose] public section
namespace Vienna35.LongOddMother

abbrev DistanceForAllOddFields : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 → QuadraticDistance F

theorem ame16_9_from_distance (hD : DistanceForAllOddFields) :
    ∃ v : Config 16 9 → ℂ, AME v :=
  oddMotherDeep_of_distance hD 3 2 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem ame16_11_from_distance (hD : DistanceForAllOddFields) :
    ∃ v : Config 16 11 → ℂ, AME v :=
  oddMotherDeep_of_distance hD 11 1 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem ame16_13_from_distance (hD : DistanceForAllOddFields) :
    ∃ v : Config 16 13 → ℂ, AME v :=
  oddMotherDeep_of_distance hD 13 1 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem ame15_range_from_distance (hD : DistanceForAllOddFields) {d : ℕ} (hd : 26671 ≤ d) :
    ∃ v : Config 15 d → ℂ, AME v :=
  Fifteen.ame15_range_after_smallMothers hd (ame16_9_from_distance hD)
    (ame16_11_from_distance hD) (ame16_13_from_distance hD)

theorem ame_odd_range_from_distance (hD : DistanceForAllOddFields) {k d : ℕ}
    (hk : 0 < k) (hd : 1 + oddManuscriptM k * oddManuscriptJstar k ≤ d) :
    ∃ v : Config (2*k+1) d → ℂ, AME v :=
  odd_manuscript_cutoff_from_long_mothers (oddMotherDeep_of_distance hD) hk hd

#print axioms ame15_range_from_distance
#print axioms ame_odd_range_from_distance
end Vienna35.LongOddMother
