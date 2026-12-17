module
public import Vienna14.MatrixInertiaSigns
public import Vienna14.TraceSignatureCount
public section
noncomputable section
namespace Vienna14
open scoped Matrix BigOperators
open Matrix

def tracePairing {A : Type*} [CommRing A] [Algebra ℝ A] (Q : A) :
    LinearMap.BilinForm ℝ A :=
  LinearMap.mk₂ ℝ (fun u v => Algebra.trace ℝ A (Q*u*v))
    (fun u v z => by simp [mul_add,add_mul])
    (fun r u v => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
    (fun u v z => by simp [mul_add])
    (fun r u v => by simp [Algebra.mul_smul_comm])

theorem tracePairing_apply {A : Type*} [CommRing A] [Algebra ℝ A] (Q u v : A) :
    tracePairing Q u v = Algebra.trace ℝ A (Q*u*v) := by
  rw [tracePairing, LinearMap.mk₂_apply]

def tracePairingMatrix {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ A) (Q : A) :
    Matrix ι ι ℝ := (tracePairing Q).toMatrix b

theorem tracePairingMatrix_apply {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ A) (Q : A) (i j : ι) :
    tracePairingMatrix b Q i j = Algebra.trace ℝ A (Q*b i*b j) := by
  rw [tracePairingMatrix,LinearMap.BilinForm.toMatrix_apply,tracePairing_apply]

theorem tracePairingMatrix_hermitian {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ A) (Q : A) :
    (tracePairingMatrix b Q).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,tracePairingMatrix_apply]
  rw [mul_right_comm]

theorem tracePairingMatrix_equiv {A ι : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ A) (Q : A) :
    (matrixQuadratic (tracePairingMatrix b Q)).Equivalent (tracePairing Q).toQuadraticMap := by
  refine ⟨⟨b.equivFun.symm,fun x => ?_⟩⟩
  rw [matrixQuadratic_apply]
  exact (LinearMap.BilinForm.dotProduct_toMatrix_mulVec b (tracePairing Q) x x).symm


open scoped BigOperators
open QuadraticMap
theorem signature_of_diagonal_with_kernel {A K ι : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup K] [Module ℝ K] [Module.Finite ℝ K] [Fintype ι]
    (Q : QuadraticForm ℝ A) (w : ι → ℝ) (E : ((ι → ℝ) × K) ≃ₗ[ℝ] A)
    (hE : ∀ z, Q (E z) = ∑ i, w i * z.1 i * z.1 i) :
    (sigPos Q : ℤ) - (sigNeg Q : ℤ) =
      ∑ i, if 0 < w i then (1:ℤ) else if w i < 0 then -1 else 0 := by
  classical
  let κ := Fin (Module.finrank ℝ K)
  let b : Module.Basis κ ℝ K := Module.finBasis ℝ K
  let e : (ι ⊕ κ → ℝ) ≃ₗ[ℝ] A :=
    ((LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ).trans
      ((LinearEquiv.refl ℝ _).prodCongr b.equivFun.symm)).trans E
  let w' : ι ⊕ κ → ℝ := Sum.elim w (fun _ => 0)
  have h : (weightedSumSquares ℝ w').Equivalent Q := by
    refine ⟨⟨e,fun x => ?_⟩⟩
    change Q (E (fun i => x (Sum.inl i), b.equivFun.symm (fun j => x (Sum.inr j)))) = _
    rw [hE,weightedSumSquares_apply,Fintype.sum_sum_type]
    simp [w',mul_assoc]
  rw [← h.sigPos_eq,← h.sigNeg_eq,weightedSumSquares_sigInt,Fintype.sum_sum_type]
  simp [w']
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h0 : 0 < w i <;> by_cases h1 : w i < 0 <;> simp [h0,h1]


open scoped BigOperators
open Matrix Polynomial

theorem RealTraceDecomposition.tracePairingMatrix_signVariations {A ι : Type*} [CommRing A]
    [Algebra ℝ A] [Module.Finite ℝ A] [Fintype (MaximalSpectrum A)] [Fintype ι]
    [DecidableEq ι] (D : RealTraceDecomposition A) (b : Module.Basis ι ℝ A) (Q : A) :
    ((tracePairingMatrix b Q).charpoly.signVariations : ℤ) -
      ((-(tracePairingMatrix b Q)).charpoly.signVariations : ℤ) = D.formSignature Q := by
  classical
  let J := Sigma (fun i : MaximalSpectrum A => Fin (RealResidueDim (D.tag i)))
  let w (j : J) := residueWeights (D.tag j.1) (D.m j.1) (D.residue Q j.1) j.2
  obtain ⟨E,hE⟩ := D.diagonalize Q
  have he := signature_of_diagonal_with_kernel (tracePairing Q).toQuadraticMap w E
    (fun z => hE z z)
  let M := tracePairingMatrix b Q
  have h := formSig_matrix_eq_signVariations M (tracePairingMatrix_hermitian b Q)
  have hb := tracePairingMatrix_equiv b Q
  rw [hb.sigPos_eq,hb.sigNeg_eq,he] at h
  exact h.symm


#print axioms RealTraceDecomposition.tracePairingMatrix_signVariations
end Vienna14

