module
public import Vienna35.ThirteenAllCutCertificates
public import Vienna35.ThirteenSmallExceptionsExact

@[expose] public section
namespace Vienna35.Thirteen

/-- The actual graph cuts are all certified. The five named mother states
are the only additional premises needed for the original thirteen-party range. -/
theorem ame13_range_of_five_mothers
    (m5 : ∃ v : Config 14 5 → ℂ, AME v) (m7 : ∃ v : Config 14 7 → ℂ, AME v)
    (m8 : ∃ v : Config 14 8 → ℂ, AME v) (m9 : ∃ v : Config 14 9 → ℂ, AME v)
    (m11 : ∃ v : Config 14 11 → ℂ, AME v) {d : ℕ} (hd : 139 ≤ d) :
    ∃ v : Config 13 d → ℂ, AME v :=
  ame13_range_of_five_mother_exceptions
    (fun _ h => thirteen_actual_cutCertificates h) m5 m7 m8 m9 m11 hd

#print axioms ame13_range_of_five_mothers
end Vienna35.Thirteen
