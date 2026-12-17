module
public import Vienna35.OddMotherFromAME
public import Vienna35.OddRangeArithmetic

@[expose] public section
namespace Vienna35
noncomputable section

/-- Construct an odd-party AME vector using no more branches than there are
orthogonal labels in a genuine even-party AME mother state. -/
theorem exists_ame_of_uniform_ensemble {n a q R : ℕ} (hn : Odd n) (ha : 0 < a)
    (hq : 0 < q) (hR : R ≤ q)
    (u : Fin R → Config n a → ℂ) (w : Fin R → ℂ) (hu : CouplingEnsemble u w)
    (hmother : ∃ v : Config (n+1) q → ℂ, AME v) :
    ∃ v : Config n (a*q) → ℂ, AME v := by
  obtain ⟨v,hv⟩ := hmother
  exact ⟨_,groupedCoupling_ame ha hq (joinedLastSite v)
    (lastSiteUniform_of_even_ame hn hv) (Fin.castLEEmb hR) u w hu⟩

/-- Combine the manuscript's exact support-size arithmetic with the actual
coupling construction. Graph/character existence and mother existence are
not inferred by this theorem. -/
theorem exists_ame_at_odd_cutoff_from_data {n a q M J Jstar R : ℕ} (hn : Odd n)
    (ha : 0 < a) (hq : 0 < q) (haM : a ≤ M) (hJJ : J ≤ Jstar)
    (hRJ : R ≤ J+1) (hd : 1 + M*Jstar ≤ a*q)
    (u : Fin R → Config n a → ℂ) (w : Fin R → ℂ) (hu : CouplingEnsemble u w)
    (hmother : ∃ v : Config (n+1) q → ℂ, AME v) : ∃ v : Config n (a*q) → ℂ, AME v :=
  exists_ame_of_uniform_ensemble hn ha hq (hRJ.trans (mother_dimension_ge_support haM hJJ hd))
    u w hu hmother

#print axioms Vienna35.exists_ame_of_uniform_ensemble
#print axioms Vienna35.exists_ame_at_odd_cutoff_from_data
end
end Vienna35
