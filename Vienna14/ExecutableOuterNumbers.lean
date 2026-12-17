module
public import Vienna14.ExecutableRatMvAlgebra
public import Vienna14.RoundingPolynomial
public import Vienna14.RoundingCells

@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
open scoped BigOperators

def rationalPolyL1 (p : ℚ[X]) : ℚ :=
  ((List.range (p.natDegree+1)).map (fun j => |p.coeff j|)).sum

def rationalPolyValueBound (p : ℚ[X]) (A : ℚ) : ℚ :=
  ((List.range (p.natDegree+1)).map (fun j => |p.coeff j| * A^j)).sum

def integerPolyL1Executable (p : ℤ[X]) : ℕ :=
  ((List.range (p.natDegree+1)).map (fun j => (p.coeff j).natAbs)).sum

def rationalPolyDerivativeExecutable (p : ℚ[X]) : ℚ[X] :=
  rationalCoeffTrunc (p.natDegree+1) (fun j => p.coeff (j+1)*(j+1))

theorem rationalPolyDerivativeExecutable_eq (p : ℚ[X]) :
    rationalPolyDerivativeExecutable p = p.derivative := by
  ext i
  rw [rationalPolyDerivativeExecutable,rationalCoeffTrunc_coeff,Polynomial.coeff_derivative]
  split
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]

theorem rationalPolyL1_cast (p : ℚ[X]) :
    (rationalPolyL1 p : ℝ) = polynomialL1 (p.map (Rat.castHom ℝ)) := by
  rw [rationalPolyL1,polynomialL1, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range,
    Polynomial.natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]
  push_cast
  simp [Polynomial.coeff_map,Function.comp_def]

theorem rationalPolyValueBound_cast (p : ℚ[X]) (A : ℚ) :
    (rationalPolyValueBound p A : ℝ) = polynomialValueBound (p.map (Rat.castHom ℝ)) A := by
  rw [rationalPolyValueBound,polynomialValueBound, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range,
    Polynomial.natDegree_map_eq_of_injective (Rat.castHom ℝ).injective]
  push_cast
  simp [Polynomial.coeff_map,Function.comp_def]

theorem integerPolyL1Executable_cast (p : ℤ[X]) :
    (integerPolyL1Executable p : ℝ) = polynomialL1 (p.map (Int.castRingHom ℝ)) := by
  rw [integerPolyL1Executable,polynomialL1, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range,
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α:=ℝ))]
  push_cast
  simp [Polynomial.coeff_map,Function.comp_def]

theorem nat_ceil_rational_cast (a : ℚ) : ⌈a⌉₊ = ⌈(a:ℝ)⌉₊ := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    exact_mod_cast (Nat.le_ceil (a:ℝ))
  · apply Nat.ceil_le.mpr
    exact_mod_cast (Nat.le_ceil a)

def etaFromIntegerHeight (A₀ : ℤ[X]) : ℚ := (1+(integerPolyL1Executable A₀:ℚ))⁻¹

def manuscriptStartExecutable (M d : ℕ) (A₀ : ℤ[X]) : ℕ :=
  ⌈8*(M:ℚ)*((d:ℚ)+1)/etaFromIntegerHeight A₀⌉₊+1

theorem etaFromIntegerHeight_cast (A₀ : ℤ[X]) :
    (etaFromIntegerHeight A₀:ℝ) = (1+polynomialL1 (A₀.map (Int.castRingHom ℝ)))⁻¹ := by
  unfold etaFromIntegerHeight
  push_cast
  rw [integerPolyL1Executable_cast]

theorem manuscriptStartExecutable_eq (M d : ℕ) (A₀ : ℤ[X]) :
    manuscriptStartExecutable M d A₀ =
      ⌈8*((M:ℝ)*((d:ℝ)+1))/(1+polynomialL1 (A₀.map (Int.castRingHom ℝ)))⁻¹⌉₊+1 := by
  unfold manuscriptStartExecutable
  rw [nat_ceil_rational_cast]
  push_cast
  rw [etaFromIntegerHeight_cast]
  rw [mul_assoc (8:ℝ) (M:ℝ) ((d:ℝ)+1)]

def manuscriptRoundScaleExecutable (degree : ℕ) (norm : ℚ) (A₀ : ℤ[X]) : ℕ :=
  ⌈8*(1+(degree:ℚ)*norm)/etaFromIntegerHeight A₀⌉₊

theorem manuscriptRoundScaleExecutable_eq (degree : ℕ) (norm : ℚ) (A₀ : ℤ[X]) :
    manuscriptRoundScaleExecutable degree norm A₀ =
      ⌈8*(1+(degree:ℝ)*(norm:ℝ))/(1+polynomialL1 (A₀.map (Int.castRingHom ℝ)))⁻¹⌉₊ := by
  unfold manuscriptRoundScaleExecutable
  rw [nat_ceil_rational_cast]
  push_cast
  rw [etaFromIntegerHeight_cast]

def manuscriptRootBoundExecutable (q : ℚ[X]) : ℚ := 2+rationalPolyL1 q

def manuscriptCoordinateBoundExecutable {m : ℕ} (q : ℚ[X]) (p : Fin m → ℚ[X]) : ℚ :=
  1+((List.finRange m).map (fun i => rationalPolyValueBound
    (rationalPolyDerivativeExecutable (p i)) (manuscriptRootBoundExecutable q))).sum

def manuscriptBracketWidthExecutable {m : ℕ} (q : ℚ[X]) (p : Fin m → ℚ[X]) (ell : ℕ) : ℚ :=
  min ((4*(ell:ℚ)*manuscriptCoordinateBoundExecutable q p)⁻¹) 1 / 2

theorem manuscriptCoordinateBoundExecutable_cast {m : ℕ} (q : ℚ[X]) (p : Fin m → ℚ[X]) :
    (manuscriptCoordinateBoundExecutable q p : ℝ) =
      1+∑ i, polynomialValueBound ((p i).map (Rat.castHom ℝ)).derivative
        (2+polynomialL1 (q.map (Rat.castHom ℝ))) := by
  unfold manuscriptCoordinateBoundExecutable manuscriptRootBoundExecutable
  rw [← List.toFinset_finRange, List.sum_toFinset _ (List.nodup_finRange _)]
  push_cast
  congr 1
  simp only [List.map_map,Function.comp_apply]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [rationalPolyValueBound_cast,rationalPolyDerivativeExecutable_eq,Polynomial.derivative_map]
  push_cast
  rw [rationalPolyL1_cast]

#print axioms manuscriptStartExecutable_eq
#print axioms manuscriptCoordinateBoundExecutable_cast
end Vienna14
