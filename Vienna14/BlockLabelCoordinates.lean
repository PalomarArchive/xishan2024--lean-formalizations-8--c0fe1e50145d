module
public import Vienna14.BlockUpperRank
public import Mathlib.Tactic

@[expose] public section
namespace Vienna14

abbrev BlockPair (e : ℕ) := {ab : Fin e × Fin e // ab.1 < ab.2}

abbrev BlockLabel (e : ℕ) := Option (Fin e ⊕ (BlockPair e × Bool))

def blockPhase : Bool → ℂ
  | false => 1
  | true => Complex.I

noncomputable def blockLabelValue {e : ℕ} : BlockLabel e → Fin e → ℂ
  | none, _ => 0
  | some (.inl a), i => if i = a then 1 else 0
  | some (.inr (ab,u)), i => if i = ab.1.1 then 1 else if i = ab.1.2 then blockPhase u else 0

def blockPairPhaseValue {e : ℕ} (p : BlockPair e) : BlockLabel e → ℂ
  | some (.inr (q,u)) => if p = q then blockPhase u else 0
  | _ => 0

theorem blockLabel_cross_value {e : ℕ} (p : BlockPair e) (l : BlockLabel e) :
    star (blockLabelValue l p.1.1) * blockLabelValue l p.1.2 = blockPairPhaseValue p l := by
  have hp : p.1.1 < p.1.2 := p.property
  cases l with
  | none => simp [blockLabelValue,blockPairPhaseValue]
  | some l =>
    rcases l with a | ⟨q,u⟩
    · simp only [blockLabelValue,blockPairPhaseValue]
      by_cases h : p.1.1 = a
      · have hn : p.1.2 ≠ a := by omega
        simp [h,hn]
      · simp [h]
    · have hq : q.1.1 < q.1.2 := q.property
      by_cases he : p = q
      · subst q
        simp [blockLabelValue,blockPairPhaseValue,hp.ne',hp.ne]
      · rw [blockPairPhaseValue,ite_eq_right he]
        by_cases ha : p.1.1 = q.1.1 ∨ p.1.1 = q.1.2
        · by_cases hb : p.1.2 = q.1.1 ∨ p.1.2 = q.1.2
          · rcases ha with ha | ha <;> rcases hb with hb | hb
            · omega
            · exact (he (Subtype.ext (Prod.ext ha hb))).elim
            · omega
            · omega
          · simp [blockLabelValue,show p.1.2 ≠ q.1.1 from fun h => hb (Or.inl h),
              show p.1.2 ≠ q.1.2 from fun h => hb (Or.inr h)]
        · simp [blockLabelValue,show p.1.1 ≠ q.1.1 from fun h => ha (Or.inl h),
            show p.1.1 ≠ q.1.2 from fun h => ha (Or.inr h)]

theorem blockLabel_reverse_cross_value {e : ℕ} (p : BlockPair e) (l : BlockLabel e) :
    star (blockLabelValue l p.1.2) * blockLabelValue l p.1.1 = star (blockPairPhaseValue p l) := by
  rw [← blockLabel_cross_value,star_mul,star_star]

def blockLabelIndicator {e : ℕ} (l m : BlockLabel e) : ℂ :=
  if l = m then 1 else 0

theorem blockLabel_extract_real_pair {e : ℕ} (p : BlockPair e) (l : BlockLabel e) :
    (1/2 : ℂ) * (blockPairPhaseValue p l + star (blockPairPhaseValue p l)) =
      blockLabelIndicator l (some (.inr (p,false))) := by
  cases l with
  | none => simp [blockPairPhaseValue,blockLabelIndicator]
  | some l =>
    rcases l with a | ⟨q,u⟩
    · simp [blockPairPhaseValue,blockLabelIndicator]
    · by_cases he : p = q
      · subst q
        cases u <;> norm_num [blockPairPhaseValue,blockLabelIndicator,blockPhase]
      · have hr : q ≠ p := Ne.symm he
        simp [blockPairPhaseValue,blockLabelIndicator,he,hr]

theorem blockLabel_extract_imag_pair {e : ℕ} (p : BlockPair e) (l : BlockLabel e) :
    (-(1/2 : ℂ) * Complex.I) * (blockPairPhaseValue p l - star (blockPairPhaseValue p l)) =
      blockLabelIndicator l (some (.inr (p,true))) := by
  cases l with
  | none => simp [blockPairPhaseValue,blockLabelIndicator]
  | some l =>
    rcases l with a | ⟨q,u⟩
    · simp [blockPairPhaseValue,blockLabelIndicator]
    · by_cases he : p = q
      · subst q
        cases u <;> simp [blockPairPhaseValue,blockLabelIndicator,blockPhase]
        ring_nf
        simp [Complex.I_sq]
      · have hr : q ≠ p := Ne.symm he
        simp [blockPairPhaseValue,blockLabelIndicator,he,hr]

#print axioms blockLabel_extract_real_pair
#print axioms blockLabel_extract_imag_pair

end Vienna14
