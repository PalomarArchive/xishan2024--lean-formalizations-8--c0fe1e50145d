module
public import Vienna35.FifteenPureAggregate
public import Vienna35.FifteenRotationBits
public import Vienna35.PureGraphAME

@[expose] public section
namespace Vienna35.Fifteen

local instance pureAMEPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem graph7_coeff_symm : ∀ i j : Fin 15, graphCoeff graph7 i j = graphCoeff graph7 j i := by
  decide +kernel

theorem graph8_coeff_symm : ∀ i j : Fin 15, graphCoeff graph8 i j = graphCoeff graph8 j i := by
  decide +kernel

theorem pure_rectangles_all_cuts {S : Finset (Fin 15)} (hS : S.card = 7) :
    Function.Injective (physicalCut graph7 pure7Encoding.decode S).mulVec ∧
    Function.Injective (physicalCut graph8 pure8Encoding.decode S).mulVec := by
  obtain ⟨k,hk,hm⟩ := has_orbit_representative (cutMask S) (cutMask_bound S)
    ((popMask_cutMask S).trans hS)
  let a : Fin 15 := ⟨k,hk⟩
  have hM : cutMask (rotatedCut a S) ∈ orbitRepresentatives := by
    rw [cutMask_rotated]
    exact hm
  have hcard : (rotatedCut a S).card = 7 := by simpa [rotatedCut] using hS
  obtain ⟨h7,h8⟩ := pure_rectangles_at_rep hM
  exact ⟨physicalCut_injective_of_rotated a S (graphCut_physical_injective hcard h7),
    physicalCut_injective_of_rotated a S (graphCut_physical_injective hcard h8)⟩

theorem ame15_at_7 : ∃ v : Config 15 7 → ℂ, AME v :=
  ame_of_pureGraph (by decide) (ZMod.finEquiv 7).toEquiv (Thirteen.primePhase 7)
    (fun i j => pure7Encoding.decode (graphCoeff graph7 i j))
    (fun i j => congrArg _ (graph7_coeff_symm i j))
    (fun S hS => (pure_rectangles_all_cuts hS).1)

theorem ame15_at_8 : ∃ v : Config 15 8 → ℂ, AME v :=
  ame_of_pureGraph (by decide) motherF8Equiv.symm motherF8Phase
    (fun i j => pure8Encoding.decode (graphCoeff graph8 i j))
    (fun i j => congrArg _ (graph8_coeff_symm i j))
    (fun S hS => (pure_rectangles_all_cuts hS).2)

#print axioms Vienna35.Fifteen.ame15_at_7
#print axioms Vienna35.Fifteen.ame15_at_8
end Vienna35.Fifteen
