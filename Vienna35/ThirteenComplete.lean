module
public import Vienna35.ThirteenRangeClosedCuts
public import Vienna35.Mother14Q5.All
public import Vienna35.Mother14Q7.All
public import Vienna35.Mother14Q8.All
public import Vienna35.Mother14Q9.All
public import Vienna35.Mother14Q11.All

@[expose] public section
namespace Vienna35

/-- The original thirteen-party statement, with graph-mixture ranks,
all six-site cut certificates, and the five short mothers discharged. -/
theorem ame13_manuscript_range (d : ℕ) (hd : 139 ≤ d) :
    ∃ v : Config 13 d → ℂ, AME v := by
  exact Thirteen.ame13_range_of_five_mothers
    PureCuts.Mother14Q5.ame_14_5
    PureCuts.Mother14Q7.ame_14_7
    PureCuts.Mother14Q8.ame_14_8
    PureCuts.Mother14Q9.ame_14_9
    PureCuts.Mother14Q11.ame_14_11
    hd

#print axioms ame13_manuscript_range
end Vienna35
