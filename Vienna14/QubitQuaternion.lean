module
public import Vienna14.CompressionMin
public import Mathlib.LinearAlgebra.Matrix.Notation
@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix
noncomputable section

def quaternionMatrix (a b : ℂ) : Square 2 := !![a,b;-star b,star a]

def IsQuaternion (Q : Square 2) : Prop := ∃ a b, Q = quaternionMatrix a b

theorem quaternionMatrix_mul (a b c d : ℂ) :
    quaternionMatrix a b * quaternionMatrix c d =
      quaternionMatrix (a*c-b*star d) (a*d+b*star c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quaternionMatrix_star (a b : ℂ) :
    (quaternionMatrix a b)ᴴ = quaternionMatrix (star a) (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix]

theorem quaternionMatrix_one : quaternionMatrix 1 0 = (1 : Square 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix]

theorem IsQuaternion.mul {A B : Square 2} (ha : IsQuaternion A) (hb : IsQuaternion B) :
    IsQuaternion (A*B) := by
  obtain ⟨a,b,rfl⟩ := ha
  obtain ⟨c,d,rfl⟩ := hb
  rw [quaternionMatrix_mul]
  exact ⟨_,_,rfl⟩

theorem IsQuaternion.star {A : Square 2} (ha : IsQuaternion A) : IsQuaternion Aᴴ := by
  obtain ⟨a,b,rfl⟩ := ha
  rw [quaternionMatrix_star]
  exact ⟨_,_,rfl⟩

theorem quaternionMatrix_mul_star (a b : ℂ) :
    quaternionMatrix a b * (quaternionMatrix a b)ᴴ =
      (((Complex.normSq a+Complex.normSq b : ℝ):ℂ)) • (1 : Square 2) := by
  rw [quaternionMatrix_star,quaternionMatrix_mul]
  have h₀ : a * -b + b * star (star a) = 0 := by rw [star_star]; ring
  have h₁ : a * star a - b * star (-b) = ((Complex.normSq a+Complex.normSq b:ℝ):ℂ) := by
    rw [star_neg,mul_neg,sub_neg_eq_add]
    simp [Complex.mul_conj]
  rw [h₀,h₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix,Matrix.smul_apply]

theorem IsQuaternion.inv_right {A : Square 2} (hA : IsQuaternion A) (hn : A ≠ 0) :
    ∃ B : Square 2, IsQuaternion B ∧ A*B=1 := by
  obtain ⟨a,b,rfl⟩ := hA
  let t := Complex.normSq a + Complex.normSq b
  have ht : t ≠ 0 := by
    intro he
    have ha : Complex.normSq a = 0 := by
      unfold t at he
      linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg b]
    have hb : Complex.normSq b = 0 := by unfold t at he; linarith
    apply hn
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionMatrix, Complex.normSq_eq_zero.mp ha,Complex.normSq_eq_zero.mp hb]
  let B := quaternionMatrix (((t⁻¹:ℝ):ℂ)*(starRingEnd ℂ) a) (((t⁻¹:ℝ):ℂ)*(-b))
  refine ⟨B,⟨_,_,rfl⟩,?_⟩
  have hB : B = (((t⁻¹:ℝ):ℂ)) • (quaternionMatrix a b)ᴴ := by
    rw [quaternionMatrix_star]
    unfold B
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionMatrix,Matrix.smul_apply] <;> ring
  rw [hB, Matrix.mul_smul,quaternionMatrix_mul_star,← smul_assoc]
  change ((((t⁻¹:ℝ):ℂ)) * (t:ℂ)) • (1 : Square 2) = _
  rw [← Complex.ofReal_mul,inv_mul_cancel₀ ht,Complex.ofReal_one,one_smul]

theorem Hermitian_traceless_i_quaternion (K : Square 2) (hK : Kᴴ = K) (ht : K.trace = 0) :
    IsQuaternion (Complex.I • K) := by
  refine ⟨Complex.I * K 0 0,Complex.I * K 0 1,?_⟩
  have h₀ : star (K 0 0) = K 0 0 := congrFun (congrFun hK 0) 0
  have h₁ : star (K 0 1) = K 1 0 := congrFun (congrFun hK 1) 0
  have h₁₁ : K 1 1 = -K 0 0 := by
    change (∑ i : Fin 2, K i i) = 0 at ht
    rw [Fin.sum_univ_two] at ht
    exact eq_neg_of_add_eq_zero_right ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.smul_apply, h₀,h₁,h₁₁, Complex.conj_I]

#print axioms IsQuaternion.inv_right
#print axioms Hermitian_traceless_i_quaternion
end
end Vienna14
