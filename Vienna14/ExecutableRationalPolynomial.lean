module
public import Vienna14.RationalBracketSearch
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
namespace Vienna14
open Polynomial
open scoped BigOperators

/-- A polynomial with finite support assembled through computable Finsupp,
not through generic noncomputable polynomial multiplication. -/
def rationalCoeffTrunc (n : ℕ) (f : ℕ → ℚ) : ℚ[X] :=
  ⟨⟨{
    support := (Finset.range n).filter (fun i => f i ≠ 0)
    toFun := fun i => if i < n then f i else 0
    mem_support_toFun := fun i => by by_cases h : i<n <;> simp [h]
  }⟩⟩

theorem rationalCoeffTrunc_coeff (n i : ℕ) (f : ℕ → ℚ) :
    (rationalCoeffTrunc n f).coeff i = if i<n then f i else 0 := rfl

theorem rationalCoeffTrunc_natDegree_le (n : ℕ) (f : ℕ → ℚ) :
    (rationalCoeffTrunc (n+1) f).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [rationalCoeffTrunc_coeff,ite_eq_right]
  omega

def executableRationalDerivative (p : ℚ[X]) : ℚ[X] :=
  rationalCoeffTrunc p.natDegree (fun j => p.coeff (j+1)*(j+1:ℚ))

theorem executableRationalDerivative_eq (p : ℚ[X]) :
    executableRationalDerivative p = p.derivative := by
  ext j
  rw [executableRationalDerivative,rationalCoeffTrunc_coeff,coeff_derivative]
  split
  · rfl
  · have H : p.natDegree < j+1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt H,zero_mul]

/-- Enumerate all bounded polynomial coefficient tables. -/
def rationalPolynomialCandidates (B : ℕ) : Finset ℚ[X] :=
  (Finset.univ : Finset (Fin (B+1) → {q // q ∈ rootSearchRationals B})).image
    (fun f => rationalCoeffTrunc (B+1) (fun j =>
      if h : j<B+1 then (f ⟨j,h⟩).1 else 0))

theorem rationalPolynomialCandidates_mem (p : ℚ[X]) (B : ℕ) (hp : p.natDegree ≤ B)
    (h : ∀ i ≤ B, p.coeff i ∈ rootSearchRationals B) :
    p ∈ rationalPolynomialCandidates B := by
  let f : Fin (B+1) → {q // q ∈ rootSearchRationals B} :=
    fun j => ⟨p.coeff j,h j (by omega)⟩
  apply Finset.mem_image.mpr
  refine ⟨f,Finset.mem_univ _,?_⟩
  ext j
  rw [rationalCoeffTrunc_coeff]
  by_cases H : j<B+1
  · simp [H,f]
  · rw [ite_eq_right H,coeff_eq_zero_of_natDegree_lt]
    omega

end Vienna14
