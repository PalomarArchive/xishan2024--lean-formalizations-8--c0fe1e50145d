module
public import Vienna35.RealCoordinates
public import Vienna35.PairMoment

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Matrix

def basisFin (n d : ℕ) : Config n d ≃ Fin (d^n) :=
  Fintype.equivFinOfCardEq (by simp [Config])

def cutLeftFin {n d : ℕ} (S : halfCuts n) : Fin (d^(n/2)) ≃ LocalConfig d S.1 :=
  (Fintype.equivFinOfCardEq (by rw [localConfig_card, (Finset.mem_powersetCard.mp S.2).2])).symm

def cutRightFin {n d : ℕ} (S : halfCuts n) : Fin (d^(n-n/2)) ≃ ComplementConfig d S.1 :=
  (Fintype.equivFinOfCardEq (by
    simp [ComplementConfig, Fintype.card_subtype_compl, (Finset.mem_powersetCard.mp S.2).2])).symm

def cutAsFin {n d : ℕ} (S : halfCuts n) :
    Fin (d^(n/2)) × Fin (d^(n-n/2)) ≃ Fin (d^n) :=
  ((cutLeftFin S).prodCongr (cutRightFin S)).trans ((cutEquiv S.1).symm.trans (basisFin n d))

def amtQuartic (n d : ℕ) : QuarticData (d^n+d^n) :=
  cutPurityQuartic (fun s : halfCuts n => cutAsFin (d := d) s) (realCoord (d^n)) (imagCoord (d^n))

def realToState {n d : ℕ} (x : Fin (d^n+d^n) → ℝ) : Config n d → ℂ :=
  coordState (d^n) x ∘ basisFin n d

theorem realToState_unit {n d : ℕ} (x : Fin (d^n+d^n) → ℝ) :
    IsUnitState (realToState x) ↔ x ∈ radiusSphere (d^n+d^n) := by
  unfold IsUnitState realToState
  rw [radiusSphere_eq, ← coordState_sum]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp (basisFin n d) (fun j => Complex.normSq (coordState (d^n) x j))]

theorem realToState_surjective {n d : ℕ} :
    Function.Surjective (realToState (n := n) (d := d)) := by
  intro v
  refine ⟨stateCoord _ (v ∘ (basisFin n d).symm), ?_⟩
  simp [realToState, coordState_stateCoord, Function.comp_assoc]

theorem cutMatrix_reduction {n d : ℕ} (S : halfCuts n) (x : Fin (d^n+d^n) → ℝ) :
    let V := cutMatrix (cutAsFin (d := d) S) (realCoord (d^n)) (imagCoord (d^n)) x
    V * Vᴴ = (cutDensity (realToState x) S.1).submatrix (cutLeftFin S) (cutLeftFin S) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cutMatrix, cutAsFin, Equiv.trans_apply,
    Equiv.prodCongr_apply, cutDensity, Matrix.submatrix_apply, reduction, Function.comp_apply,
    realToState, coordState]
  exact Equiv.sum_comp (cutRightFin (d := d) S) (fun j =>
    coordState (d^n) x (basisFin n d ((cutEquiv S.1).symm (cutLeftFin (d := d) S a, j))) *
    star (coordState (d^n) x (basisFin n d ((cutEquiv S.1).symm (cutLeftFin (d := d) S b, j)))))

theorem amtQuartic_value {n d : ℕ} (x : Fin (d^n+d^n) → ℝ) :
    realValue x (amtQuartic n d) =
      ∑ S ∈ halfCuts n, (Matrix.trace (cutDensity (realToState x) S * cutDensity (realToState x) S)).re := by
  rw [amtQuartic, cutPurityQuartic_value]
  change (∑ S : halfCuts n, _) = _
  rw [← Finset.sum_attach (halfCuts n)]
  apply Finset.sum_congr rfl
  intro S _
  dsimp only
  rw [cutMatrix_reduction]
  rw [trace_reindexed_mul]

theorem amtQuartic_homogeneous (n d : ℕ) : (amtQuartic n d).IsHomogeneous 4 :=
  cutPurityQuartic_homogeneous _ _ _

theorem amtQuartic_height (n d : ℕ) :
    mvL1 integerAbsSeminorm (amtQuartic n d) ≤ 16 * cutCount n * ((d^n : ℕ) : ℝ)^2 := by
  simpa [amtQuartic, cutCount, Fintype.card_coe, Finset.card_powersetCard] using
    (cutPurityQuartic_height (fun S : halfCuts n => cutAsFin (d := d) S)
      (realCoord (d^n)) (imagCoord (d^n)))

#print axioms Vienna35.amtQuartic_value
end
end Vienna35
