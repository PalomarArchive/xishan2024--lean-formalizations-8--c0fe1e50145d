module
public import Vienna14.ExecutableRationalPolynomial
public import Vienna14.BezoutCertifiedRootScan
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace Vienna14
open Polynomial
open scoped BigOperators

def rationalProductCoeff (p q : ℚ[X]) (n : ℕ) : ℚ :=
  ∑ ij ∈ Finset.antidiagonal n, p.coeff ij.1*q.coeff ij.2

theorem rationalProductCoeff_eq (p q : ℚ[X]) (n : ℕ) :
    rationalProductCoeff p q n = (p*q).coeff n := by rw [Polynomial.coeff_mul]; rfl

def bezoutCheckBound (p S B : ℚ[X]) : ℕ :=
  max (S.natDegree+p.natDegree) (B.natDegree+(executableRationalDerivative p).natDegree)

def executableBezoutCheck (p S B : ℚ[X]) : Bool :=
  (List.range (bezoutCheckBound p S B+1)).all (fun n =>
    decide (rationalProductCoeff S p n + rationalProductCoeff B (executableRationalDerivative p) n =
      if n=0 then 1 else 0))

theorem executableBezoutCheck_spec (p S B : ℚ[X]) :
    executableBezoutCheck p S B = true ↔ S*p+B*p.derivative=1 := by
  unfold executableBezoutCheck
  rw [List.all_eq_true]
  simp_rw [decide_eq_true_eq,List.mem_range]
  simp_rw [rationalProductCoeff_eq, executableRationalDerivative_eq,← Polynomial.coeff_add,
    ← Polynomial.coeff_one]
  constructor
  · intro H
    ext n
    by_cases h : n<bezoutCheckBound p S B+1
    · exact H n h
    · have hb : (S*p+B*p.derivative).natDegree ≤ bezoutCheckBound p S B := by
        unfold bezoutCheckBound
        rw [executableRationalDerivative_eq]
        exact Polynomial.natDegree_add_le_of_degree_le
          ((Polynomial.natDegree_mul_le).trans (le_max_left _ _))
          ((Polynomial.natDegree_mul_le).trans (le_max_right _ _))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.coeff_one,ite_eq_right]
      omega
  · intro H
    simp [H]

def executableBezoutCandidates (p : ℚ[X]) (n : ℕ) : Finset (ℚ[X] × ℚ[X]) :=
  ((rationalPolynomialCandidates n).product (rationalPolynomialCandidates n)).filter
    (fun q => executableBezoutCheck p q.1 q.2 = true)

theorem executableBezoutCandidates_exists (p : ℚ[X]) (hp : p.Separable) :
    ∃ n : ℕ, (executableBezoutCandidates p n).Nonempty := by
  obtain ⟨S,B,H⟩ := hp
  let M := max S.natDegree B.natDegree
  let sz (a : ℚ) := a.num.natAbs + a.den
  let N := 1+M+∑ i ∈ Finset.range (M+1), (sz (S.coeff i) + sz (B.coeff i))
  have hMN : M ≤ N := by dsimp [N]; omega
  have Hcoeff (q : ℚ[X]) (hq : q.natDegree ≤ M)
      (hQ : ∀ i, sz (q.coeff i) ≤ sz (S.coeff i)+sz (B.coeff i)) :
      ∀ i ≤ N, q.coeff i ∈ rootSearchRationals N := by
    intro i _
    by_cases hi : i≤M
    · have Hs := Finset.single_le_sum (f := fun j => sz (S.coeff j)+sz (B.coeff j))
        (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : i<M+1))
      have Hq := (hQ i).trans Hs
      have HQ : sz (q.coeff i) ≤ N := Hq.trans (by dsimp only [N]; omega)
      dsimp only [sz] at HQ
      exact rootSearchRationals_mem (q := q.coeff i) (by omega) (by omega)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      apply rootSearchRationals_mem (q := 0)
      · simp
      · change 1≤N; dsimp [N]; omega
  refine ⟨N,⟨(S,B),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩⟩⟩
  · exact rationalPolynomialCandidates_mem S N ((le_max_left _ _).trans hMN)
      (Hcoeff S (le_max_left _ _) (fun _ => by omega))
  · exact rationalPolynomialCandidates_mem B N ((le_max_right _ _).trans hMN)
      (Hcoeff B (le_max_right _ _) (fun _ => by omega))
  · exact (executableBezoutCheck_spec p S B).mpr H

/-- The bounded scans are searched until the exact coefficient check succeeds.
The proof of termination is erased by the executable evaluator. -/
def executableBezoutBudget (p : ℚ[X]) (hp : p.Separable) : ℕ :=
  Nat.find (executableBezoutCandidates_exists p hp)

theorem executableBezoutBudget_spec (p : ℚ[X]) (hp : p.Separable) :
    (executableBezoutCandidates p (executableBezoutBudget p hp)).Nonempty :=
  Nat.find_spec (executableBezoutCandidates_exists p hp)

end Vienna14
