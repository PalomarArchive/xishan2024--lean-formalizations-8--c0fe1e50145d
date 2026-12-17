module
public import Vienna14.ExecutableOuterFromDimensions
public import Vienna14.ExecutableRoundedDecision
@[expose] public section
namespace Vienna14

instance executableNeedsRepresentativesDecidable (n e : ℕ) : Decidable (needsRepresentatives n e) := by
  unfold needsRepresentatives
  infer_instance

def executableSelectedRepresentatives (n e : ℕ) (hn : 0 < n) : List (ErrorCoord n e → ℤ) :=
  if needsRepresentatives n e then
    executableActualRoundedList n (blockCeil n (e*e+1)) e (blockCeil_pos hn (by omega))
  else []

/-- Exact all-branch dimension algorithm on dimensions alone, with the
first failing retained rounded representative when the coefficient test
fails. The direct and large-e branches never generate the list. -/
def executableVienna14Outcome (n e : ℕ) (hn : 0 < n) :
    ℕ × Option (ErrorCoord n e → ℤ) :=
  let L := executableSelectedRepresentatives n e hn
  (dimensionFromRepresentatives n e L,firstFailureFromRepresentatives n (blockCeil n (e*e+1)) e L)

theorem executableSelectedRepresentatives_spec (n e : ℕ) (hn : 0 < n) :
    let k := blockCeil n (e*e+1)
    let L := executableSelectedRepresentatives n e hn
    L.length ≤ (3+4*e+8*(4*(2*n*k)+7)*5^(2*n*k))^(2*e*n^2) ∧
    (∀ v ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ)))) ∧
    (needsRepresentatives n e → RoundedListDecides n k e L) := by
  intro k L
  have hk : 0 < k := blockCeil_pos hn (by omega)
  by_cases h : needsRepresentatives n e
  · have hL : L = executableActualRoundedList n k e hk := by
      unfold L executableSelectedRepresentatives
      rw [ite_eq_left h]
    rw [hL]
    obtain ⟨hbound,hind,hdec⟩ := executableActualRoundedList_spec n k e hk
    refine ⟨hbound.trans (manuscript_model_bound_explicit n k e),hind,fun _ => ⟨hind,hdec.trans ?_⟩⟩
    constructor
    · intro h a ha
      exact (executableIntegerModelTest_iff n k e hk a).mp (List.all_eq_true.mp h _ ha)
    · intro h
      exact List.all_eq_true.mpr fun a ha => (executableIntegerModelTest_iff n k e hk a).mpr (h a ha)
  · have hL : L = [] := by
      unfold L executableSelectedRepresentatives
      rw [ite_eq_right h]
    rw [hL]
    exact ⟨Nat.zero_le _, by simp,fun h' => (h h').elim⟩

theorem executableVienna14Outcome_exact {n e : ℕ} (hn : 0 < n) (he : e ≤ n*n) :
    let k := blockCeil n (e*e+1)
    let T := executableVienna14Outcome n e hn
    ExactDimensionalGuarantee n e T.1 ∧
    ∀ v, T.2 = some v →
      T.1 = k-1 ∧
      LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ))) ∧
      ∀ j (X : Frame n j), Isometry X →
        Corrects X (Submodule.span ℂ (Set.range (coordinatesToErrors (fun i => (v i:ℝ))))) → j ≤ k-1 := by
  intro k T
  let L := executableSelectedRepresentatives n e hn
  have hk : 0 < k := blockCeil_pos hn (by omega)
  obtain ⟨_,hi,hd⟩ := executableSelectedRepresentatives_spec n e hn
  refine ⟨dimensionFromRepresentatives_exact hn he L hd,fun v hv => ?_⟩
  have hf : firstFailureFromRepresentatives n k e L = some v := hv
  refine ⟨?_,firstFailureFromRepresentatives_witness hk L hi hf⟩
  have hneed : needsRepresentatives n e := by
    by_contra hh
    have h0 : L = [] := by unfold L executableSelectedRepresentatives; rw [ite_eq_right hh]
    simp [firstFailureFromRepresentatives,h0] at hf
  have hbad := List.find?_some (p := fun u => !(executableIntegerModelTest n k e u)) hf
  have hnot : L.all (executableIntegerModelTest n k e) ≠ true := by
    intro ht
    have ht' := List.all_eq_true.mp ht v (List.mem_of_find?_eq_some hf)
    simp [ht'] at hbad
  let δ := (e*e+1)*k-n
  let b := min k δ
  change e < n ∧ 2 < k ∧ e*e < b*(2*δ-b) at hneed
  have hdir : ¬ (k ≤ 2 ∨ b*(2*δ-b) ≤ e*e) := by omega
  change dimensionFromRepresentatives n e L = k-1
  unfold dimensionFromRepresentatives
  change (if e<n then if k ≤ 2 ∨ b*(2*δ-b) ≤ e*e then k
    else if L.all (executableIntegerModelTest n k e) = true then k else k-1 else 1) = k-1
  rw [ite_eq_left hneed.1,ite_eq_right hdir,ite_eq_right hnot]

theorem executableVienna14Outcome_first_failure_iff {n e : ℕ} (hn : 0 < n) :
    (executableVienna14Outcome n e hn).2 ≠ none ↔
    needsRepresentatives n e ∧
      (executableSelectedRepresentatives n e hn).all
        (executableIntegerModelTest n (blockCeil n (e*e+1)) e) ≠ true := by
  unfold executableVienna14Outcome firstFailureFromRepresentatives
  dsimp only
  simp only [ne_eq,List.find?_eq_none,List.all_eq_true]
  constructor
  · intro hf
    refine ⟨?_,?_⟩
    · by_contra h
      apply hf
      intro a ha
      simp [executableSelectedRepresentatives,h] at ha
    · intro ht
      exact hf (fun a ha => by simp [ht a ha])
  · rintro ⟨_,hn⟩ hh
    apply hn
    intro a ha
    specialize hh a ha
    simpa using hh


theorem executableVienna14Outcome_first_prefix {n e : ℕ} (hn : 0 < n)
    {v : ErrorCoord n e → ℤ} (hv : (executableVienna14Outcome n e hn).2 = some v) :
    let k := blockCeil n (e*e+1)
    let L := executableSelectedRepresentatives n e hn
    executableIntegerModelTest n k e v = false ∧
      ∃ pre post, L = pre ++ v :: post ∧
        ∀ u ∈ pre, executableIntegerModelTest n k e u = true := by
  intro k L
  have hf : L.find? (fun u => !(executableIntegerModelTest n k e u)) = some v := hv
  obtain ⟨hv',pre,post,hpart,hpre⟩ := List.find?_eq_some_iff_append.mp hf
  refine ⟨by simpa using hv',pre,post,hpart,fun u hu => ?_⟩
  simpa using hpre u hu

#print axioms executableVienna14Outcome_exact
#print axioms executableVienna14Outcome_first_failure_iff
end Vienna14
