module

public import Vienna35.Purity
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Vienna35
open scoped BigOperators Matrix
open Matrix

abbrev Config (n d : ℕ) := Fin n → Fin d
abbrev LocalConfig {n : ℕ} (d : ℕ) (S : Finset (Fin n)) := (i : ↥S) → Fin d
abbrev ComplementConfig {n : ℕ} (d : ℕ) (S : Finset (Fin n)) :=
  (i : {i : Fin n // i ∉ S}) → Fin d

def cutEquiv {n d : ℕ} (S : Finset (Fin n)) :
    Config n d ≃ LocalConfig d S × ComplementConfig d S :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Fin d)

noncomputable def cutDensity {n d : ℕ} (v : Config n d → ℂ) (S : Finset (Fin n)) :
    Matrix (LocalConfig d S) (LocalConfig d S) ℂ :=
  reduction (v ∘ (cutEquiv S).symm)

def IsUnitState {n d : ℕ} (v : Config n d → ℂ) : Prop :=
  ∑ x, Complex.normSq (v x) = 1

theorem cutDensity_trace {n d : ℕ} {v : Config n d → ℂ} (hv : IsUnitState v)
    (S : Finset (Fin n)) : Matrix.trace (cutDensity v S) = 1 := by
  unfold cutDensity
  rw [trace_reduction]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp (cutEquiv S).symm (fun x => (Complex.normSq (v x) : ℂ))]
  exact_mod_cast hv

theorem localConfig_card {n d : ℕ} (S : Finset (Fin n)) :
    Fintype.card (LocalConfig d S) = d ^ S.card := by
  simp [LocalConfig]

noncomputable def cutDistance {n d : ℕ} (v : Config n d → ℂ) (S : Finset (Fin n)) : ℝ :=
  frobeniusSq (cutDensity v S - ((d ^ S.card : ℕ) : ℂ)⁻¹ • 1)

def AME {n d : ℕ} (v : Config n d → ℂ) : Prop :=
  IsUnitState v ∧ ∀ S : Finset (Fin n), S.card = n / 2 →
    cutDensity v S = ((d ^ S.card : ℕ) : ℂ)⁻¹ • 1

noncomputable def totalDeficit {n d : ℕ} (v : Config n d → ℂ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n / 2), cutDistance v S

theorem totalDeficit_nonneg {n d : ℕ} (v : Config n d → ℂ) : 0 ≤ totalDeficit v :=
  Finset.sum_nonneg fun _ _ => frobeniusSq_nonneg _

theorem ame_iff_totalDeficit_zero {n d : ℕ} (v : Config n d → ℂ) :
    AME v ↔ IsUnitState v ∧ totalDeficit v = 0 := by
  have hzero : ∀ S : Finset (Fin n), cutDistance v S = 0 ↔
      cutDensity v S = ((d ^ S.card : ℕ) : ℂ)⁻¹ • 1 := by
    intro S
    rw [cutDistance, frobeniusSq_eq_zero_iff, sub_eq_zero]
  unfold AME totalDeficit
  rw [Finset.sum_eq_zero_iff_of_nonneg (f := cutDistance v) (fun _ _ => frobeniusSq_nonneg _)]
  simp [Finset.mem_powersetCard, hzero]

theorem cutDistance_eq_swap_deficit {n d : ℕ} (hd : 0 < d)
    {v : Config n d → ℂ} (hv : IsUnitState v) (S : Finset (Fin n)) :
    (cutDistance v S : ℂ) =
      swapExpectation (v ∘ (cutEquiv S).symm) - ((d ^ S.card : ℕ) : ℂ)⁻¹ := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [swapExpectation_eq_trace_sq]
  change _ = Matrix.trace (cutDensity v S * cutDensity v S) - _
  rw [purity_deficit (cutDensity v S) (reduction_conjTranspose _) (cutDensity_trace hv S)]
  rw [localConfig_card]
  unfold cutDistance
  ring

end Vienna35

#print axioms Vienna35.cutDensity_trace
#print axioms Vienna35.ame_iff_totalDeficit_zero
#print axioms Vienna35.cutDistance_eq_swap_deficit
