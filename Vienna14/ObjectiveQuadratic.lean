module
public import Vienna14.CompressionQuadratic

@[expose] public section
namespace Vienna14
open Matrix Filter Asymptotics
open scoped Matrix Topology BigOperators

theorem compressed_hermitian {n k : ℕ} (X : Frame n k) (H : Square n) (hH : Hᴴ = H) :
    (compress X H)ᴴ = compress X H := by rw [← compress_star, hH]

/-- Actual Stiefel objective along one normal path with its exact coefficients. -/
theorem normalPath_objective_quadratic {n k p m : ℕ}
    (H : Fin m → Square n) (X : Frame n k) (U : Frame n p) (Y : Frame p k)
    (hk : 0 < k) (hH : ∀ j, (H j)ᴴ = H j)
    (hX : Isometry X) (hU : Isometry U) (hUX : Uᴴ * X = 0) :
    let R := fun j => offDiagonalCompression (H j) X U
    let T := fun j => tracelessPart (compress X (H j))
    let D := fun j => shiftedComplement (H j) X U
    HasQuadraticApprox (fun t => compressionObjective H (exponentialNormalPath X U Y t))
      (compressionObjective H X) (compressionLinear R T Y)
      (compressionQuadratic R T D (∑ j, T j * T j) Y) := by
  let R := fun j => offDiagonalCompression (H j) X U
  let T := fun j => tracelessPart (compress X (H j))
  let D := fun j => shiftedComplement (H j) X U
  let B := fun j => tracelessPart (crossCompression (R j) Y)
  let C := fun j => tracelessPart (secondCompression (T j) (D j) Y)
  let M (j : Fin m) (t : ℝ) := tracelessPart (compress (exponentialNormalPath X U Y t) (H j))
  have hTrace (j : Fin m) : (T j).trace = 0 := tracelessPart_trace hk _
  have hHerm (j : Fin m) : (T j)ᴴ = T j :=
    tracelessPart_hermitian _ (compressed_hermitian X _ (hH j))
  have hEntry (j : Fin m) :
      HasQuadraticApprox (fun t => frobeniusSq (M j t)) (frobeniusSq (T j))
        (4 * (Yᴴ * R j * T j).trace.re)
        (frobeniusSq (B j) + 2 * (T j * (Yᴴ * D j * Y)).trace.re -
          2 * ((T j * T j) * (Yᴴ * Y)).trace.re) := by
    have hM : HasMatrixQuadratic (M j) (T j) (B j) (C j) :=
      (normalPath_compress_quadratic (H j) X U Y (hH j) hX hU hUX).traceless
    have h := ((hM.mul hM).trace).map Complex.reCLM
    change HasQuadraticApprox (fun t => (M j t * M j t).trace.re)
      (T j * T j).trace.re (T j * B j + B j * T j).trace.re
      (T j * C j + B j * B j + C j * T j).trace.re at h
    have hnorm (t : ℝ) : (M j t * M j t).trace.re = frobeniusSq (M j t) :=
      trace_sq_re_eq_frobeniusSq _ (tracelessPart_hermitian _
        (compressed_hermitian _ _ (hH j)))
    rw [show (fun t => (M j t * M j t).trace.re) = fun t => frobeniusSq (M j t)
          from funext hnorm, trace_sq_re_eq_frobeniusSq _ (hHerm j)] at h
    have h1 := variation_first_coeff (T j) (R j) Y (hHerm j) (hTrace j)
    have h2 := variation_second_coeff (T j) (R j) Y (D j) (hTrace j)
    change (T j * B j + B j * T j).trace.re = _ at h1
    change (T j * C j + B j * B j + C j * T j).trace.re = _ at h2
    rwa [h1, h2] at h
  have hlin : (∑ j, 4 * (Yᴴ * R j * T j).trace.re) = compressionLinear R T Y := by
    rw [compressionLinear, ← Finset.mul_sum, Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [← Matrix.mul_assoc]
    congr 1
    exact (map_sum Complex.reCLM _ _).symm
  have hquad : (∑ j, (frobeniusSq (B j) + 2 * (T j * (Yᴴ * D j * Y)).trace.re -
      2 * ((T j*T j) * (Yᴴ * Y)).trace.re)) =
      compressionQuadratic R T D (∑ j, T j*T j) Y := by
    rw [compressionQuadratic, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    have hf : (∑ j, (T j * (Yᴴ * D j * Y)).trace.re) =
        (∑ j, (T j * (Yᴴ * D j * Y)).trace).re := (map_sum Complex.reCLM _ _).symm
    have hh : (∑ j, ((T j*T j) * (Yᴴ * Y)).trace.re) =
        (∑ j, ((T j*T j) * (Yᴴ * Y)).trace).re := (map_sum Complex.reCLM _ _).symm
    rw [hf, hh]
    rfl
  have hs := HasQuadraticApprox.sum Finset.univ _ _ _ _ (fun j _ => hEntry j)
  rw [hlin, hquad] at hs
  exact hs

end Vienna14
#print axioms Vienna14.normalPath_objective_quadratic

