module
public import Vienna14.ExecutableBezoutCheck

@[expose] public section
namespace Vienna14
open Polynomial

/-- Total executable count-free root isolation for monic separable rational
polynomials. The search over rational coefficient tables is intentionally
exhaustive, not an implementation of Sturm or the manuscript's complexity
bound. Separability is a proof-only input, not an oracle. -/
def executableRationalRootIsolation (p : ℚ[X]) (hp : p.Separable) (ε : ℚ) :
    Finset (ℚ × ℚ) :=
  (executableBezoutCandidates p (executableBezoutBudget p hp)).biUnion
    (fun q => rationalBezoutRootScan p q.2 ε)

theorem executableRationalRootIsolation_covers (p : ℚ[X]) (hp : p.Separable)
    (hm : p.Monic) (ε : ℚ) (hε : 0 < ε) :
    ∀ x : ℝ, (p.map (Rat.castHom ℝ)).eval x = 0 →
      ∃ q ∈ executableRationalRootIsolation p hp ε, x ∈ Set.Icc (q.1:ℝ) (q.2:ℝ) ∧ q.2-q.1 ≤ ε ∧
        ∀ y ∈ Set.Icc (q.1:ℝ) (q.2:ℝ), (p.map (Rat.castHom ℝ)).eval y = 0 → y=x := by
  obtain ⟨⟨S,B⟩,hQ⟩ := executableBezoutBudget_spec p hp
  have H := (executableBezoutCheck_spec p S B).mp (Finset.mem_filter.mp hQ).2
  intro x hx
  obtain ⟨q,hq,hrest⟩ := rationalBezoutRootScan_covers p S B ε hε hm hp.map H x hx
  exact ⟨q,Finset.mem_biUnion.mpr ⟨(S,B),hQ,hq⟩,hrest⟩


end Vienna14

#print axioms Vienna14.executableRationalRootIsolation_covers
