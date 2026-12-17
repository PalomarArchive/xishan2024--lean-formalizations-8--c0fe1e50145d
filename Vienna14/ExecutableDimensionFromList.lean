module
public import Vienna14.ExecutableCodeObjective
public import Vienna14.ManuscriptExactGuarantee

@[expose] public section
namespace Vienna14

/-- The exact output stage after obtaining the manuscript's rounded
independent representatives. This function does not generate the list. -/
def dimensionFromRepresentatives (n e : ℕ) (L : List (ErrorCoord n e → ℤ)) : ℕ :=
  let k := blockCeil n (e*e+1)
  let δ := (e*e+1)*k-n
  let b := min k δ
  if e < n then
    if k ≤ 2 ∨ b*(2*δ-b) ≤ e*e then k
    else if L.all (executableIntegerModelTest n k e) then k else k-1
  else 1

def RoundedListDecides (n k e : ℕ) (L : List (ErrorCoord n e → ℤ)) : Prop :=
  (∀ a ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (a i:ℝ)))) ∧
  ((∀ a, LinearIndependent ℂ (coordinatesToErrors a) → correctsCoordinates n k e a) ↔
    ∀ a ∈ L, correctsCoordinates n k e (fun i => (a i:ℝ)))

def needsRepresentatives (n e : ℕ) : Prop :=
  let k := blockCeil n (e*e+1)
  let δ := (e*e+1)*k-n
  let b := min k δ
  e < n ∧ 2 < k ∧ e*e < b*(2*δ-b)

theorem dimensionFromRepresentatives_exact {n e : ℕ}
    (hn : 0 < n) (he : e ≤ n*n) (L : List (ErrorCoord n e → ℤ))
    (hL : needsRepresentatives n e → RoundedListDecides n (blockCeil n (e*e+1)) e L) :
    ExactDimensionalGuarantee n e (dimensionFromRepresentatives n e L) := by
  classical
  unfold dimensionFromRepresentatives
  let k := blockCeil n (e*e+1)
  let δ := (e*e+1)*k-n
  let b := min k δ
  change ExactDimensionalGuarantee n e
    (if e < n then
      if k ≤ 2 ∨ b*(2*δ-b) ≤ e*e then k
      else if L.all (executableIntegerModelTest n k e) = true then k else k-1
    else 1)
  by_cases hlt : e < n
  · by_cases hdir : k ≤ 2 ∨ b*(2*δ-b) ≤ e*e
    · rw [if_pos hlt,if_pos hdir]
      exact manuscript_direct_exact hlt hdir
    · have hk : 0 < k := by omega
      have hlarge : 2 < k := by omega
      have hneed : needsRepresentatives n e := by
        change e < n ∧ 2 < k ∧ e*e < b*(2*δ-b)
        exact ⟨hlt,hlarge,by omega⟩
      obtain ⟨hi,hu⟩ := hL hneed
      by_cases hb : L.all (executableIntegerModelTest n k e) = true
      · have hpass : ∀ a ∈ L, correctsCoordinates n k e (fun i => (a i:ℝ)) := by
          intro a ha
          exact (executableIntegerModelTest_iff n k e hk a).mp (List.all_eq_true.mp hb _ ha)
        have hexact : ExactDimensionalGuarantee n e k := by
          refine ⟨?_,generalBlock_upper_witness hlt⟩
          intro A hA
          have hz := hu.mpr hpass (errorCoordinates A) (by simpa [coordinatesToErrors_errorCoordinates])
          simpa [correctsCoordinates,coordinatesToErrors_errorCoordinates] using hz
        rw [if_pos hlt,if_neg hdir,if_pos hb]
        exact hexact
      · have hf : ∃ a ∈ L, executableIntegerModelTest n k e a ≠ true := by
          by_contra! h
          exact hb (List.all_eq_true.mpr h)
        obtain ⟨a,ha,hbad⟩ := hf
        let A := coordinatesToErrors (fun i => (a i:ℝ))
        have hbound (j : ℕ) (X : Frame n j) (hX : Isometry X)
            (hC : Corrects X (Submodule.span ℂ (Set.range A))) : j ≤ k-1 := by
          by_contra! hj
          apply hbad
          exact (executableIntegerModelTest_iff n k e hk a).mpr
            (exists_smaller_correcting_frame X hX hC (by omega))
        have hexact : ExactDimensionalGuarantee n e (k-1) := by
          refine ⟨?_,A,hi _ ha,hbound⟩
          intro B _
          have h := generalBlock_adjacent_lower hn B
          change ∃ X : Frame n (max 1 (k-1)), Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range B)) at h
          have hmax : max 1 (k-1) = k-1 := by omega
          rw [hmax] at h
          exact h
        rw [if_pos hlt,if_neg hdir,if_neg hb]
        exact hexact
  · rw [if_neg hlt]
    exact manuscript_many_error_exact hn (by omega) he

/-- Returning the first failed integer model preserves the increasing
order supplied by the root sampler. -/
def firstFailureFromRepresentatives (n k e : ℕ) (L : List (ErrorCoord n e → ℤ)) :
    Option (ErrorCoord n e → ℤ) :=
  L.find? fun v => !(executableIntegerModelTest n k e v)

#print axioms dimensionFromRepresentatives_exact
end Vienna14
