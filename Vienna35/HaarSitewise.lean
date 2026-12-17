module
public import Vienna35.HaarScalarity
public import Vienna35.PairMoment

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

variable {S A I : Type*} [Fintype S] [Fintype A] [Fintype I] [DecidableEq I]

/-- Transpose site/replica coordinates to group by whole replicas. -/
def replicaCoordinates : (I → S → A) ≃ (S → I → A) where
  toFun x s i := x i s
  invFun x i s := x s i
  left_inv _ := rfl
  right_inv _ := rfl

theorem sitewise_projector_in_replica_coordinates :
    (symmetricMatrix : Matrix (S → I → A) (S → I → A) ℂ).submatrix
        (replicaCoordinates (I := I) (S := S) (A := A))
        (replicaCoordinates (I := I) (S := S) (A := A)) =
      replicaProjector := by
  ext x y
  simp only [symmetricMatrix, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, replicaProjector, complexSitePerm_apply, Fintype.card_perm]
  congr 1
  apply Finset.sum_congr (by ext; simp)
  intro p _
  have he : (replicaCoordinates y = fun s i => replicaCoordinates x s (p i)) ↔
      y = x ∘ p := by
    constructor
    · intro h
      exact replicaCoordinates.injective h
    · rintro rfl
      rfl
  rw [if_congr he rfl rfl]
  by_cases h : y = x ∘ p <;> simp [h]

theorem trace_replicaProjector_eq_sitewise :
    (replicaProjector (X := S → A) (I := I)).trace =
    (symmetricMatrix : Matrix (S → I → A) (S → I → A) ℂ).trace := by
  rw [← sitewise_projector_in_replica_coordinates]
  exact Equiv.sum_comp replicaCoordinates (fun x : S → I → A => symmetricMatrix x x)

/-- The manuscript's sitewise permutation average is exactly the normalized
spherical tensor moment, in whole-replica coordinates. The denominator
here is the trace of the symmetrizer, prior to its binomial evaluation. -/
theorem haarMoment_eq_normalized_sitewise (v₀ : UnitVectors (S → A)) :
    haarMoment (X := S → A) (I := I) =
      ((symmetricMatrix : Matrix (S → I → A) (S → I → A) ℂ).trace)⁻¹ •
        (symmetricMatrix : Matrix (S → I → A) (S → I → A) ℂ).submatrix
          (replicaCoordinates (I := I) (S := S) (A := A))
          (replicaCoordinates (I := I) (S := S) (A := A)) := by
  rw [sitewise_projector_in_replica_coordinates, haarMoment_eq_normalized_projector v₀,
    trace_replicaProjector_eq_sitewise]

#print axioms Vienna35.haarMoment_eq_normalized_sitewise
end
end Vienna35
