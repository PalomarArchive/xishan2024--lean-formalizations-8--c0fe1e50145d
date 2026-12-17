module
public import Vienna14.QubitQuaternion
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix
noncomputable section

def quaternionLinear : (Fin 4 → ℝ) →ₗ[ℝ] Square 2 where
  toFun x := quaternionMatrix ⟨x 0,x 1⟩ ⟨x 2,x 3⟩
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [quaternionMatrix,Pi.add_apply,add_comm])
  map_smul' a x := by
    ext i j
    fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [quaternionMatrix,Pi.smul_apply,
      Matrix.smul_apply,Complex.real_smul])

theorem exists_quaternionLinear_of_IsQuaternion {A : Square 2} (hA : IsQuaternion A) :
    ∃ x, quaternionLinear x = A := by
  obtain ⟨a,b,rfl⟩ := hA
  use ![a.re,a.im,b.re,b.im]
  change quaternionMatrix ⟨a.re,a.im⟩ ⟨b.re,b.im⟩ = quaternionMatrix a b
  rfl

def realTracePair {p : ℕ} (Y Z : Frame p 2) : ℝ := (Yᴴ*Z).trace.re

theorem realTracePair_add_left {p : ℕ} (X Y Z : Frame p 2) :
    realTracePair (X+Y) Z = realTracePair X Z + realTracePair Y Z := by
  simp [realTracePair,Matrix.conjTranspose_add,Matrix.add_mul,Matrix.trace_add,Complex.add_re]

theorem realTracePair_smul_left {p : ℕ} (a : ℝ) (Y Z : Frame p 2) :
    realTracePair (a • Y) Z = a * realTracePair Y Z := by
  rw [realTracePair,realTracePair,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.trace_smul]
  exact Complex.smul_re _ _

theorem realTracePair_add_right {p : ℕ} (X Y Z : Frame p 2) :
    realTracePair X (Y+Z) = realTracePair X Y + realTracePair X Z := by
  simp [realTracePair,Matrix.mul_add,Matrix.trace_add,Complex.add_re]

theorem realTracePair_smul_right {p : ℕ} (a : ℝ) (Y Z : Frame p 2) :
    realTracePair Y (a • Z) = a * realTracePair Y Z := by
  rw [realTracePair,realTracePair,Matrix.mul_smul,Matrix.trace_smul]
  exact Complex.smul_re _ _

theorem realTracePair_right_rotate {p : ℕ} (Y Z : Frame p 2) (u : Square 2) :
    realTracePair (Y*u) Z = realTracePair Y (Z*uᴴ) := by
  simp only [realTracePair,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm,Matrix.mul_assoc]

def quaternionConstraint {ι : Type*} {p : ℕ} (r : ι → Frame p 2) :
    Frame p 2 →ₗ[ℝ] (ι → Fin 4 → ℝ) where
  toFun Y i j := realTracePair Y (r i * quaternionLinear (Pi.single j 1))
  map_add' X Y := by ext i j; exact realTracePair_add_left _ _ _
  map_smul' a X := by ext i j; exact realTracePair_smul_left _ _ _

/-- Fewer generators than rows leave a nonzero direction orthogonal to
every quaternion right-multiple of every generator. -/
theorem exists_quaternion_orthogonal {ι : Type*} [Fintype ι] {p : ℕ}
    (r : ι → Frame p 2) (h : Fintype.card ι < p) :
    ∃ Y : Frame p 2, Y ≠ 0 ∧ ∀ i Q, IsQuaternion Q → realTracePair Y (r i*Q) = 0 := by
  classical
  let C := quaternionConstraint r
  have hnd : ¬ Function.Injective C := by
    intro hC
    have hf := LinearMap.finrank_le_finrank_of_injective hC
    rw [Module.finrank_matrix, Module.finrank_pi_fintype,Complex.finrank_real_complex] at hf
    simp [Module.finrank_pi] at hf
    omega
  have hne : C.ker ≠ ⊥ := fun h => hnd (LinearMap.ker_eq_bot.mp h)
  obtain ⟨Y,hYker,hY⟩ := C.ker.ne_bot_iff.mp hne
  have hker := LinearMap.mem_ker.mp hYker
  refine ⟨Y,hY,fun i Q hQ => ?_⟩
  obtain ⟨v,rfl⟩ := exists_quaternionLinear_of_IsQuaternion hQ
  have hv : (∑ j : Fin 4, v j • Pi.single j (1:ℝ)) = v := by
    ext k
    simp [Pi.single_apply]
  rw [← hv, map_sum, Matrix.mul_sum]
  have hsum (f : Fin 4 → Frame p 2) :
      realTracePair Y (∑ i, f i) = ∑ i, realTracePair Y (f i) := by
    let F : Frame p 2 →ₗ[ℝ] ℝ :=
      ⟨⟨realTracePair Y,realTracePair_add_right Y⟩,fun a Z => realTracePair_smul_right a Y Z⟩
    exact map_sum F _ _
  rw [hsum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,Matrix.mul_smul,realTracePair_smul_right]
  have he := congrFun (congrFun hker i) j
  change realTracePair Y (r i * quaternionLinear (Pi.single j 1)) = 0 at he
  rw [he,mul_zero]

#print axioms exists_quaternion_orthogonal
end
end Vienna14
