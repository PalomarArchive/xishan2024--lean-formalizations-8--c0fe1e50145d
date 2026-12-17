module
public import Vienna14.BlockLabelCoordinates

@[expose] public section
namespace Vienna14
open scoped BigOperators
open Matrix

theorem blockPhase_norm {u : Bool} : star (blockPhase u) * blockPhase u = 1 := by
  cases u <;> simp [blockPhase,Complex.I_sq]

/-- After extracting the pair labels in the off-diagonal products,
subtracting their diagonal contributions isolates a standard basis label. -/
theorem blockLabel_diag_value {e : ℕ} (a : Fin e) (l : BlockLabel e) :
    star (blockLabelValue l a) * blockLabelValue l a =
      blockLabelIndicator l (some (.inl a)) +
      ∑ p : BlockPair e × Bool, if a = p.1.1.1 ∨ a = p.1.1.2 then
        blockLabelIndicator l (some (.inr p)) else 0 := by
  classical
  cases l with
  | none => simp [blockLabelValue,blockLabelIndicator]
  | some l =>
    rcases l with b | ⟨p,u⟩
    · by_cases he : a = b
      · subst b; simp [blockLabelValue,blockLabelIndicator]
      · simp [blockLabelValue,blockLabelIndicator,he,Ne.symm he]
    · rw [Finset.sum_eq_single (p,u)]
      · have hne : p.1.1 ≠ p.1.2 := p.property.ne
        by_cases h₁ : a = p.1.1
        · simp [h₁,blockLabelValue,blockLabelIndicator]
        · by_cases h₂ : a = p.1.2
          · simpa [h₂,hne.symm,blockLabelValue,blockLabelIndicator] using (blockPhase_norm (u := u))
          · simp [h₁,h₂,blockLabelValue,blockLabelIndicator]
      · rintro ⟨q,v⟩ _ hne
        have hh : (p,u) ≠ (q,v) := Ne.symm hne
        simp [blockLabelIndicator,hh]
      · simp

#print axioms blockLabel_diag_value

end Vienna14
