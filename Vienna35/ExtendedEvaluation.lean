module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic

@[expose] public section
namespace Vienna35
noncomputable section
open Polynomial
open scoped BigOperators Classical

def coefficientPolynomial {F : Type*} [Field F] {k : ℕ} (a : Fin k → F) : F[X] :=
  ∑ i, monomial i.val (a i)

theorem coefficientPolynomial_coeff {F : Type*} [Field F] {k : ℕ} (a : Fin k → F) (i : Fin k) :
    (coefficientPolynomial a).coeff i.val = a i := by
  simp [coefficientPolynomial, finset_sum_coeff, coeff_monomial, Fin.val_inj]

theorem coefficientPolynomial_coeff_ge {F : Type*} [Field F] {k : ℕ} (a : Fin k → F)
    (r : ℕ) (hr : k ≤ r) : (coefficientPolynomial a).coeff r = 0 := by
  simp only [coefficientPolynomial, finset_sum_coeff, coeff_monomial]
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (by omega : (i : ℕ) ≠ r)]

def extendedEvaluation {F : Type*} [Field F] (k : ℕ) (p : F[X]) : Option F → F
  | none => p.coeff (k-1)
  | some t => p.eval t

/-- Distinct projective evaluation positions form an information set, including infinity. -/
theorem extendedEvaluation_injective {F : Type*} [Field F] {k : ℕ} (hk : 0 < k)
    (points : Fin k → Option F) (hp : Function.Injective points) :
    Function.Injective (fun a : Fin k → F => fun i => extendedEvaluation k (coefficientPolynomial a) (points i)) := by
  intro a b he
  let P := coefficientPolynomial a - coefficientPolynomial b
  have heval (i : Fin k) : extendedEvaluation k P (points i) = 0 := by
    have h := congrFun he i
    cases hi : points i <;> simp [P, extendedEvaluation, hi, sub_eq_zero] at * <;> assumption
  have hdeg : P.natDegree ≤ k-1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    have hkr : k ≤ r := by omega
    simp [P, coefficientPolynomial_coeff_ge _ _ hkr]
  have hP : P = 0 := by
    by_contra hn
    let allowed : Finset (Fin k) := Finset.univ.filter (fun i => (points i).isSome)
    let xs : Finset F := allowed.image (fun i => (points i).getD 0)
    have hsub : xs ⊆ P.roots.toFinset := by
      intro z hz
      obtain ⟨i,hmem,rfl⟩ := Finset.mem_image.mp hz
      have hi := (Finset.mem_filter.mp hmem).2
      have hh := heval i
      cases hp' : points i <;> simp [hp'] at hi hh ⊢
      exact ⟨hn,hh⟩
    have hcard : xs.card = allowed.card := by
      apply Finset.card_image_of_injOn
      intro i hi j hj h
      have hpi := (Finset.mem_filter.mp hi).2
      have hpj := (Finset.mem_filter.mp hj).2
      apply hp
      cases hi' : points i <;> cases hj' : points j <;>
        simp [hi',hj'] at hpi hpj h ⊢ <;> assumption
    have hbounded : allowed.card ≤ P.natDegree := by
      rw [← hcard]
      exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    by_cases hnone : ∃ i, points i = none
    · obtain ⟨i,hi⟩ := hnone
      have ha : allowed = Finset.univ.erase i := by
        ext j
        by_cases hj : j = i
        · simp [allowed, hj, hi]
        · have hpn : points j ≠ none := fun e => hj (hp (e.trans hi.symm))
          cases hj' : points j <;> simp [allowed, hj, hj'] at hpn ⊢
      have hz : P.coeff (k-1) = 0 := by simpa [hi, extendedEvaluation] using heval i
      have hd := Polynomial.leadingCoeff_ne_zero.mpr hn
      rw [ha, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hbounded
      rw [← Polynomial.coeff_natDegree, le_antisymm hdeg hbounded, hz] at hd
      exact hd rfl
    · have ha : allowed = Finset.univ := by
        ext j
        have hj : points j ≠ none := fun e => hnone ⟨j,e⟩
        cases hj' : points j <;> simp [allowed, hj'] at hj ⊢
      rw [ha, Finset.card_univ, Fintype.card_fin] at hbounded
      omega
  have hpoly : coefficientPolynomial a = coefficientPolynomial b := sub_eq_zero.mp hP
  funext i
  simpa [coefficientPolynomial_coeff] using congrArg (fun p : F[X] => p.coeff i.val) hpoly

#print axioms Vienna35.extendedEvaluation_injective
end
end Vienna35
