module
public import Vienna35.LongOddMotherConcreteDistance
public import Vienna35.LongOddMotherAssembly

@[expose] public section
namespace Vienna35

/-- The original continuous sufficient range for every odd number of parties,
with the graph, finite mixture, and all required even mother states supplied. -/
theorem ame_odd_manuscript_range {k d : ℕ} (hk : 0 < k)
    (hd : 1 + oddManuscriptM k * oddManuscriptJstar k ≤ d) :
    ∃ v : Config (2*k+1) d → ℂ, AME v :=
  LongOddMother.ame_odd_range_from_distance LongOddMother.quadratic_distance hk hd

#print axioms ame_odd_manuscript_range
end Vienna35
