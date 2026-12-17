module
public import Vienna14.RationalOuterHeight
public import Vienna14.ExactManuscriptCoverage
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
noncomputable section

def ratSpecializeOuter {M : ℕ} (H : MvPolynomial (Fin M) ℚ) (d : ℕ)
    (hd : H.totalDegree < d-1) (u : ℕ) : ℚ[X] :=
  (ratOuterWeightedCharpoly H d hd).map (Polynomial.evalRingHom (u:ℚ))

theorem ratSpecializeOuter_cast {M : ℕ} (H : MvPolynomial (Fin M) ℚ) (d : ℕ)
    (hd : H.totalDegree < d-1) (hreal : (MvPolynomial.map (Rat.castHom ℝ) H).totalDegree < d-1)
    (u : ℕ) :
    (ratSpecializeOuter H d hd u).map (Rat.castHom ℝ) =
      (outerWeightedCharpoly (MvPolynomial.map (Rat.castHom ℝ) H) d hreal).map
        (Polynomial.evalRingHom (u:ℝ)) := by
  unfold ratSpecializeOuter
  rw [← ratOuterWeightedCharpoly_cast _ _ hd hreal,Polynomial.map_map,Polynomial.map_map]
  congr 1
  apply RingHom.ext
  intro p
  change (Rat.castHom ℝ) (p.eval (u:ℚ)) = (p.map (Rat.castHom ℝ)).eval (u:ℝ)
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (Rat.castHom ℝ) (u:ℚ)).symm

#print axioms ratSpecializeOuter_cast
end
end Vienna14
