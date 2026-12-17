module
public import Vienna14.Objective
public import Vienna14.Hermitian
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix

noncomputable def tracelessPart {k : ℕ} (A : Square k) : Square k :=
  A - (A.trace / (k : ℂ)) • (1 : Square k)

noncomputable def compressionObjective {n k m : ℕ} (H : Fin m → Square n)
    (X : Frame n k) : ℝ :=
  ∑ j, frobeniusSq (tracelessPart (compress X (H j)))

theorem complex_trace_continuous {k : ℕ} : Continuous (fun M : Square k => M.trace) := by
  unfold Matrix.trace Matrix.diag
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)

theorem tracelessPart_continuous {k : ℕ} : Continuous (tracelessPart : Square k → Square k) :=
  continuous_id.sub ((complex_trace_continuous.div_const _).smul continuous_const)

theorem frobeniusSq_continuous {k : ℕ} : Continuous (frobeniusSq : Square k → ℝ) :=
  continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))

theorem compressionObjective_continuous {n k m : ℕ} (H : Fin m → Square n) :
    Continuous (compressionObjective H : Frame n k → ℝ) := by
  unfold compressionObjective
  apply continuous_finsetSum
  intro j _
  refine frobeniusSq_continuous.comp (tracelessPart_continuous.comp ?_)
  exact (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id

theorem isometry_entry_normSq_le_one {n k : ℕ} (X : Frame n k) (hX : Isometry X)
    (i : Fin n) (j : Fin k) : Complex.normSq (X i j) ≤ 1 := by
  have h := congrArg (fun M : Square k => (M j j).re) (hX : Xᴴ * X = 1)
  have hs : (∑ a : Fin n, Complex.normSq (X a j)) = 1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true] at h
    change Complex.reLm (∑ a : Fin n, (starRingEnd ℂ) (X a j) * X a j) = (1 : ℂ).re at h
    rw [map_sum] at h
    change (∑ a : Fin n, ((starRingEnd ℂ) (X a j) * X a j).re) = (1 : ℂ).re at h
    simpa only [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
      Complex.ofReal_re, Complex.one_re] using h
  rw [← hs]
  exact Finset.single_le_sum (fun a _ => Complex.normSq_nonneg (X a j)) (Finset.mem_univ i)

theorem isCompact_isometries {n k : ℕ} :
    IsCompact {X : Frame n k | Isometry X} := by
  have hc : IsClosed {X : Frame n k | Isometry X} :=
    isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset hc ?_
  intro X hX i j
  rw [Metric.mem_closedBall, dist_zero_right]
  have hh := isometry_entry_normSq_le_one X hX i j
  rw [Complex.normSq_eq_norm_sq] at hh
  nlinarith [norm_nonneg (X i j)]

theorem exists_isometry_of_fin_le {n k : ℕ} (hk : k ≤ n) :
    ∃ X : Frame n k, Isometry X := by
  classical
  let e : Fin k ↪ Fin n := Fin.castLEEmb hk
  let X : Frame n k := fun i j => if i = e j then 1 else 0
  refine ⟨X,?_⟩
  change Xᴴ * X = 1
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases hab : a = b
  · subst b
    simp [X, apply_ite, Finset.sum_ite_eq']
  · rw [ite_eq_right hab]
    apply Finset.sum_eq_zero
    intro i _
    by_cases ha : i = e a
    · have hb : i ≠ e b := fun he => hab (e.injective (ha.symm.trans he))
      simp [X, hb]
    · simp [X, ha]

/-- Attainment of the actual variational objective on the Stiefel set. -/
theorem exists_compression_minimizer {n k m : ℕ} (hk : k ≤ n)
    (H : Fin m → Square n) :
    ∃ X : Frame n k, Isometry X ∧
      ∀ Y : Frame n k, Isometry Y → compressionObjective H X ≤ compressionObjective H Y := by
  obtain ⟨X,hX⟩ := exists_isometry_of_fin_le hk
  exact isCompact_isometries.exists_isMinOn ⟨X,hX⟩ (compressionObjective_continuous H).continuousOn
end Vienna14
#print axioms Vienna14.exists_compression_minimizer

