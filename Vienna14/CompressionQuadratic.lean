module
public import Vienna14.MatrixQuadratic
public import Vienna14.CompressionCoeff

@[expose] public section
namespace Vienna14
open Matrix Filter Asymptotics
open scoped Matrix Topology BigOperators

namespace HasMatrixQuadratic
theorem trace {k : ℕ} {f : ℝ → Square k} {a b c : Square k}
    (hf : HasMatrixQuadratic f a b c) :
    HasQuadraticApprox (fun t => (f t).trace) a.trace b.trace c.trace :=
  HasQuadraticApprox.sum Finset.univ (fun i t => f t i i)
    (fun i => a i i) (fun i => b i i) (fun i => c i i) (fun i _ => hf i i)

theorem traceless {k : ℕ} {f : ℝ → Square k} {a b c : Square k}
    (hf : HasMatrixQuadratic f a b c) :
    HasMatrixQuadratic (fun t => tracelessPart (f t)) (tracelessPart a)
      (tracelessPart b) (tracelessPart c) := by
  intro i j
  have ht := hf.trace.mul
    (HasQuadraticApprox.const ((k : ℂ)⁻¹ * (1 : Square k) i j))
  simpa [tracelessPart, div_eq_mul_inv, mul_assoc] using (hf i j).sub ht
end HasMatrixQuadratic

def offDiagonalCompression {n k p : ℕ} (H : Square n) (X : Frame n k) (U : Frame n p) :
    Frame p k := Uᴴ * H * X

noncomputable def shiftedComplement {n k p : ℕ} (H : Square n) (X : Frame n k)
    (U : Frame n p) : Square p :=
  compress U H - ((compress X H).trace / (k : ℂ)) • (1 : Square p)

/-- Exact compression matrix jet of the isometric normal path. -/
theorem normalPath_compress_quadratic {n k p : ℕ}
    (H : Square n) (X : Frame n k) (U : Frame n p) (Y : Frame p k)
    (hH : Hᴴ = H) (hX : Isometry X) (hU : Isometry U) (hUX : Uᴴ * X = 0) :
    HasMatrixQuadratic (fun t => compress (exponentialNormalPath X U Y t) H)
      (compress X H) (crossCompression (offDiagonalCompression H X U) Y)
      (secondCompression (tracelessPart (compress X H)) (shiftedComplement H X U) Y) := by
  let V := U * Y
  let W := -(2 : ℂ)⁻¹ • (X * (Yᴴ * Y))
  have hP : HasMatrixQuadratic (exponentialNormalPath X U Y) X V W :=
    normalPath_matrix_quadratic X U Y hX hU hUX
  have h := (hP.star.mul (HasMatrixQuadratic.const H)).mul hP
  have hB : (Xᴴ * H) * V + ((Xᴴ * (0 : Square n)) + Vᴴ * H) * X =
      crossCompression (offDiagonalCompression H X U) Y := by
    simp only [V, crossCompression, offDiagonalCompression, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc, Matrix.mul_zero, zero_add]
  have hC : (Xᴴ * H) * W + (Xᴴ * (0 : Square n) + Vᴴ * H) * V +
        (Xᴴ * (0 : Square n) + Vᴴ * (0 : Square n) + Wᴴ * H) * X =
      secondCompression (tracelessPart (compress X H)) (shiftedComplement H X U) Y := by
    simp only [Matrix.mul_zero, zero_add]
    let P := Yᴴ * Y
    let G := compress X H
    let D := compress U H
    let lam := G.trace / (k : ℂ)
    have hw : Wᴴ = -(2 : ℂ)⁻¹ • (P * Xᴴ) := by
      rw [show W = -(2 : ℂ)⁻¹ • (X * P) from rfl, Matrix.conjTranspose_smul]
      have hc : star (-(2 : ℂ)⁻¹) = -(2 : ℂ)⁻¹ := by
        change (starRingEnd ℂ) (-(2 : ℂ)⁻¹) = _
        simp only [map_neg, map_inv₀]
        exact congrArg (fun z : ℂ => -z⁻¹) (map_natCast (starRingEnd ℂ) 2)
      rw [hc, Matrix.conjTranspose_mul]
      simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have ha : (Xᴴ * H) * W = -(2 : ℂ)⁻¹ • (G * P) := by
      rw [show W = -(2 : ℂ)⁻¹ • (X * P) from rfl, Matrix.mul_smul]
      simp only [G, compress, Matrix.mul_assoc]
    have hb : Vᴴ * H * V = Yᴴ * D * Y := by
      simp only [V, D, compress, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hc : Wᴴ * H * X = -(2 : ℂ)⁻¹ • (P * G) := by
      rw [hw, Matrix.smul_mul, Matrix.smul_mul]
      simp only [G, compress, Matrix.mul_assoc]
    rw [ha, hb, hc]
    change -(2 : ℂ)⁻¹ • (G * P) + Yᴴ * D * Y + -(2 : ℂ)⁻¹ • (P * G) =
      secondCompression (G - lam • 1) (D - lam • 1) Y
    rw [secondCompression]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_sub, smul_add, smul_smul]
    have hh : (2 : ℂ)⁻¹ * lam = lam / 2 := by ring
    simp only [hh, neg_smul]
    have hs : (lam / 2) • P + (lam / 2) • P = lam • P := by
      rw [← add_smul]
      congr 1
      ring
    change _ = Yᴴ * D * Y - lam • P -
      ((2 : ℂ)⁻¹ • (P*G) - (lam/2) • P + ((2 : ℂ)⁻¹ • (G*P) - (lam/2) • P))
    rw [← hs]
    abel
  intro i j
  have hh := h i j
  rw [hB, hC] at hh
  exact hh

end Vienna14
#print axioms Vienna14.normalPath_compress_quadratic

