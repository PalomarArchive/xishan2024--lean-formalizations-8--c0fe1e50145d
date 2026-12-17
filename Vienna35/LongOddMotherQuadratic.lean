module
public import Vienna35.LongOddMotherParent
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section
namespace Vienna35.LongOddMother
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
section QuadraticField
open Polynomial

noncomputable def oddQuadraticPolynomial (α : K) : K[X] := X^2-C α
abbrev OddParentQuadratic (α : K) := AdjoinRoot (oddQuadraticPolynomial α)

theorem oddQuadraticPolynomial_degree (α : K) : (oddQuadraticPolynomial α).natDegree = 2 :=
  Polynomial.natDegree_X_pow_sub_C

theorem oddQuadraticPolynomial_irreducible (α : K) (hα : ¬ IsSquare α) :
    Irreducible (oddQuadraticPolynomial α) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [oddQuadraticPolynomial_degree]
    decide
  · intro t ht
    apply hα
    have ht' : t^2 = α := by
      apply sub_eq_zero.mp
      simpa [oddQuadraticPolynomial,IsRoot] using ht
    exact ⟨t, by simpa [pow_two] using ht'.symm⟩

instance oddQuadraticPolynomial_factIrreducible (α : K) [ha : Fact (¬ IsSquare α)] :
    Fact (Irreducible (oddQuadraticPolynomial α)) :=
  ⟨oddQuadraticPolynomial_irreducible α ha.out⟩

noncomputable instance oddParentQuadratic_fintype (α : K) [ha : Fact (¬ IsSquare α)] :
    Fintype (OddParentQuadratic α) :=
  let e : OddParentQuadratic α ≃ (Fin (oddQuadraticPolynomial α).natDegree → K) :=
    (AdjoinRoot.powerBasisAux (oddQuadraticPolynomial_irreducible α ha.out).ne_zero).repr.toEquiv.trans
      Finsupp.equivFunOnFinite
  Fintype.ofEquiv _ e.symm

theorem oddParentQuadratic_finrank (α : K) :
    Module.finrank K (OddParentQuadratic α) = 2 := by
  change Module.finrank K (K[X] ⧸ Ideal.span {oddQuadraticPolynomial α}) = 2
  rw [finrank_quotient_span_eq_natDegree,oddQuadraticPolynomial_degree]

noncomputable def oddParentTheta (α : K) : OddParentQuadratic α :=
  AdjoinRoot.root (oddQuadraticPolynomial α)

theorem oddParentTheta_square (α : K) :
    (oddParentTheta α)^2 = algebraMap K (OddParentQuadratic α) α := by
  apply sub_eq_zero.mp
  have h := AdjoinRoot.mk_self (f := oddQuadraticPolynomial α)
  change AdjoinRoot.mk (oddQuadraticPolynomial α) (X^2-C α) = 0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
  exact h

theorem oddParentTheta_frob (α : K) [hα : Fact (¬ IsSquare α)] (hodd : ringChar K ≠ 2) :
    parentFrob (K:=K) (oddParentTheta α) = -oddParentTheta α := by
  have ha : α ≠ 0 := by rintro rfl; exact hα.out ⟨0,by simp⟩
  let θ := oddParentTheta α
  let σ := parentFrob (K:=K) (E:=OddParentQuadratic α)
  have hsq : θ^2 = algebraMap K _ α := oddParentTheta_square α
  have hsqs : (σ θ)^2 = θ^2 := by rw [← map_pow, hsq]; exact parentFrob_fixed α
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqs with h | h
  · have ht : θ ≠ 0 := by
      intro h
      have hz : algebraMap K (OddParentQuadratic α) α = 0 := hsq.symm.trans (by simp [h])
      exact ha ((map_eq_zero_iff (algebraMap K (OddParentQuadratic α)) (algebraMap K (OddParentQuadratic α)).injective).mp hz)
    have hc := Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hodd)
    have hq : Fintype.card K = 2*(Fintype.card K/2)+1 := by
      have hl : 1 < Fintype.card K := Fintype.one_lt_card
      omega
    have hh : θ ^ Fintype.card K = θ := (parentFrob_apply (K:=K) θ).symm.trans h
    rw [hq,pow_succ] at hh
    have hone : θ^(2*(Fintype.card K/2)) = 1 := mul_right_cancel₀ ht (hh.trans (one_mul _).symm)
    rw [pow_mul,hsq,← map_pow] at hone
    have hz : α^(Fintype.card K / 2) = 1 := by
      apply (algebraMap K (OddParentQuadratic α)).injective
      simpa using hone
    exact False.elim (hα.out ((FiniteField.isSquare_iff hodd ha).mpr hz))
  · exact h

theorem exists_oddParentQuadratic_parameters (α : K) [hα : Fact (¬IsSquare α)] (hodd : ringChar K ≠ 2) :
    ∃ P : OddParentParameters K (OddParentQuadratic α), P.α = α ∧
      (oddParentTheta α)^2 = algebraMap K (OddParentQuadratic α) P.α ∧
      parentFrob (K:=K) (oddParentTheta α) = -oddParentTheta α ∧
      P.matrix * (P.matrix.map (parentFrob (K:=K)))ᵀ = -1 := by
  obtain ⟨P,hP⟩ := exists_oddParentParameters_at (E:=OddParentQuadratic α)
    (oddParentQuadratic_finrank α) hodd α hα.out
  exact ⟨P,hP,by rw [hP]; exact oddParentTheta_square α,oddParentTheta_frob α hodd,
    P.orthogonality (oddParentQuadratic_finrank α)⟩

#print axioms exists_oddParentQuadratic_parameters
end QuadraticField
end Vienna35.LongOddMother
