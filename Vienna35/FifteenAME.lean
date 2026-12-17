module
public import Vienna35.LongOddMotherConcreteDistance
public import Vienna35.LongOddMotherAssembly

@[expose] public section
namespace Vienna35

/-- Original manuscript’s sufficient continuous range at fifteen parties. -/
theorem ame15_range {d : ℕ} (hd : 26671 ≤ d) :
    ∃ v : Config 15 d → ℂ, AME v :=
  LongOddMother.ame15_range_from_distance LongOddMother.quadratic_distance hd

#print axioms ame15_range
end Vienna35
