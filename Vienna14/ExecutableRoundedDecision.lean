module
public import Vienna14.ExecutableRoundedRepresentativeList
public import Vienna14.ExecutableDimensionFromList
public import Vienna14.ManuscriptExplicitSize

@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
open scoped BigOperators

theorem firstFailureFromRepresentatives_witness {n k e : ℕ}
    (hk : 0 < k) (L : List (ErrorCoord n e → ℤ))
    (hL : ∀ a ∈ L, LinearIndependent ℂ (coordinatesToErrors (fun i => (a i:ℝ))))
    {v : ErrorCoord n e → ℤ} (hv : firstFailureFromRepresentatives n k e L = some v) :
    LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ))) ∧
    ∀ j (X : Frame n j), Isometry X →
      Corrects X (Submodule.span ℂ (Set.range (coordinatesToErrors (fun i => (v i:ℝ))))) → j ≤ k-1 := by
  unfold firstFailureFromRepresentatives at hv
  refine ⟨hL _ (List.mem_of_find?_eq_some hv),?_⟩
  intro j X hX hc
  have hbad := List.find?_some (p := fun u => !(executableIntegerModelTest n k e u)) hv
  by_contra! hj
  have h : executableIntegerModelTest n k e v = true :=
    (executableIntegerModelTest_iff n k e hk v).mpr
      (exists_smaller_correcting_frame X hX hc (by omega))
  simp [h] at hbad

/-- Executable ordered roots, midpoint rounding, rational Gram and
coefficient tests, final dimension and first failure, for the certified
rational inputs supplied by the mathematical sampler. -/
theorem executable_rounded_dimension_spec {n e : ℕ} (hn : 0 < n) (he : e ≤ n*n) :
    let k := blockCeil n (e*e+1)
    ∃ (q : ℚ[X]) (hq : q.Separable) (p : ErrorCoord n e → ℚ[X]) (ell : ℕ) (ε : ℚ),
      let L := executableRoundedRepresentativeList n e p ell q hq ε
      L.length ≤ (3+4*e+8*(4*(2*n*k)+7)*5^(2*n*k))^(2*e*n^2) ∧
      ExactDimensionalGuarantee n e (dimensionFromRepresentatives n e L) ∧
      ∀ v, firstFailureFromRepresentatives n k e L = some v →
        LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ))) ∧
        ∀ j (X : Frame n j), Isometry X →
          Corrects X (Submodule.span ℂ (Set.range (coordinatesToErrors (fun i => (v i:ℝ))))) → j ≤ k-1 := by
  intro k
  have hk : 0 < k := blockCeil_pos hn (by omega)
  obtain ⟨q,hq,p,ell,ε,hbound,hind,hdec⟩ := executableRoundedRepresentativeList_spec n k e hk
  let L := executableRoundedRepresentativeList n e p ell q hq ε
  have hs : RoundedListDecides n k e L := by
    refine ⟨hind,hdec.trans ?_⟩
    constructor
    · intro h a ha
      exact (executableIntegerModelTest_iff n k e hk a).mp (List.all_eq_true.mp h _ ha)
    · intro h
      exact List.all_eq_true.mpr (fun a ha => (executableIntegerModelTest_iff n k e hk a).mpr (h a ha))
  exact ⟨q,hq,p,ell,ε,hbound.trans (manuscript_model_bound_explicit n k e),
    dimensionFromRepresentatives_exact hn he L (fun _ => hs),fun _ hv => firstFailureFromRepresentatives_witness hk L hind hv⟩

#print axioms executable_rounded_dimension_spec
end Vienna14
