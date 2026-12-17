module
public import Vienna35.AMEBounds

@[expose] public section
namespace Vienna35
noncomputable section

theorem heightBound_pos (n d : ℕ) (hd : 0 < d) : 0 < heightBound n d := by
  unfold heightBound heightBase
  have h : 0 < d ^ (n/2) := pow_pos hd _
  positivity

/-- At any order, a strict reverse comparison rules out AME. -/
theorem no_AME_of_reverse {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (s : ℕ)
    (h : ((d^(n/2) : ℕ) : ℤ)^s * AMEnumerationInt n d s <
      (((2*s).factorial : ℕ) : ℤ) * (((n.choose (n/2) : ℕ) : ℤ) * (((d^(n/2) : ℕ) : ℤ)-1))^s) :
    ¬ ∃ v : Config n d → ℂ, AME v :=
  fun ⟨v,hv⟩ => (not_le.mpr h) ((AMEtrace_int_inequality hn hd s).mp (AMEtrace_ge_of_ame hn hd s hv))

/-- The exact manuscript finite integer iff for every n,d ≥ 2. -/
theorem AME_iff_integer_criterion {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (∃ v : Config n d → ℂ, AME v) ↔
      let r := cutoffOrder (d^n) (heightBound n d)
      ((d^(n/2) : ℕ) : ℤ)^r * AMEnumerationInt n d r ≥
      (((2*r).factorial : ℕ) : ℤ) * (((n.choose (n/2) : ℕ) : ℤ) * (((d^(n/2) : ℕ) : ℤ)-1))^r := by
  let r := cutoffOrder (d^n) (heightBound n d)
  change _ ↔ ((d^(n/2) : ℕ) : ℤ)^r * _ ≥ _
  rw [← AMEtrace_int_inequality hn hd r]
  constructor
  · rintro ⟨v,hv⟩
    exact AMEtrace_ge_of_ame hn hd r hv
  · by_contra! h
    obtain ⟨htrace, hnone⟩ := h
    obtain ⟨v,hv,hmax,hgap⟩ := exists_max_witness_gap hn hd
    have hupper := AMEtrace_le_of_witness_max hn hd r (witness_nonneg hn hd hv) hmax
    have hstrict := cutoff_moment_lt_one (pow_pos (by omega : 0 < d) n)
      (heightBound_pos n d (by omega)) (witness_nonneg hn hd hv) (hgap (fun ⟨y,hy⟩ => hnone y hy))
    exact (not_lt.mpr htrace) (hupper.trans_lt hstrict)

#print axioms Vienna35.AME_iff_integer_criterion
#print axioms Vienna35.no_AME_of_reverse
end
end Vienna35
