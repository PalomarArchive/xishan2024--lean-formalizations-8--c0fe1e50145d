module
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Vienna35
open MvPolynomial

variable {X : Type*}

abbrev PairedPolynomial (X : Type*) := MvPolynomial (X ⊕ X) ℂ

noncomputable def conjugateSubstitution : PairedPolynomial X →ₐ[ℂ] PairedPolynomial X :=
  aeval (Sum.elim
    (fun j => MvPolynomial.X (Sum.inl j) + C Complex.I * MvPolynomial.X (Sum.inr j))
    (fun j => MvPolynomial.X (Sum.inl j) - C Complex.I * MvPolynomial.X (Sum.inr j)))

noncomputable def conjugateSubstitutionInv : PairedPolynomial X →ₐ[ℂ] PairedPolynomial X :=
  aeval (Sum.elim
    (fun j => C (2⁻¹ : ℂ) * (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j)))
    (fun j => C (-(Complex.I / 2)) * (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j))))

theorem conjugateSubstitution_left_inverse :
    (conjugateSubstitutionInv (X := X)).comp conjugateSubstitution = AlgHom.id ℂ _ := by
  have hI : (C Complex.I : PairedPolynomial X) * C (-(Complex.I / 2)) = C (2⁻¹ : ℂ) := by
    rw [← map_mul]
    congr 1
    rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]
    ring
  have h2 : (C (2⁻¹ : ℂ) : PairedPolynomial X) + C (2⁻¹ : ℂ) = 1 := by
    rw [← map_add, ← map_one C]
    congr 1
    norm_num
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;>
    simp only [AlgHom.comp_apply, AlgHom.id_apply, conjugateSubstitution,
      conjugateSubstitutionInv, aeval_X, Sum.elim_inl, Sum.elim_inr,
      map_add, map_mul, map_sub, aeval_C, algebraMap_eq, ← mul_assoc, hI]
  · rename_i j
    rw [← mul_add]
    rw [show MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j) +
        (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) =
        MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inl j) by ring]
    rw [← two_mul, ← mul_assoc, show (2 : PairedPolynomial X) = 1 + 1 by ring,
      mul_add, mul_one, h2, one_mul]
  · rename_i j
    rw [← mul_sub]
    rw [show MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j) -
        (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)) =
        MvPolynomial.X (Sum.inr j) + MvPolynomial.X (Sum.inr j) by ring]
    rw [← two_mul, ← mul_assoc, show (2 : PairedPolynomial X) = 1 + 1 by ring,
      mul_add, mul_one, h2, one_mul]

/-- Polynomial uniqueness on the real slice of the complex coordinate space. -/
theorem polynomial_zero_of_real_slice (p : PairedPolynomial X)
    (h : ∀ r : X ⊕ X → ℝ, eval (fun i => (r i : ℂ)) p = 0) : p = 0 := by
  let S : Set ℂ := Set.range Complex.ofReal
  have hs : S.Infinite := Set.infinite_range_of_injective Complex.ofReal_injective
  apply MvPolynomial.funext_set (fun _ => S) (fun _ => hs)
  intro v hv
  have hh : ∀ i, ∃ a : ℝ, (a : ℂ) = v i := fun i => hv i (Set.mem_univ _)
  choose a ha using hh
  have he : (fun i => (a i : ℂ)) = v := funext ha
  simpa [he] using h a

theorem eval_conjugateSubstitution (r : X ⊕ X → ℝ) (p : PairedPolynomial X) :
    eval (fun i => (r i : ℂ)) (conjugateSubstitution p) =
      eval (Sum.elim (fun i => (r (Sum.inl i) : ℂ) + Complex.I * (r (Sum.inr i) : ℂ))
        (fun i => star ((r (Sum.inl i) : ℂ) + Complex.I * (r (Sum.inr i) : ℂ)))) p := by
  let z (i : X) : ℂ := (r (Sum.inl i) : ℂ) + Complex.I * (r (Sum.inr i) : ℂ)
  have h' : (aeval (fun i => (r i : ℂ))).comp (conjugateSubstitution (X := X)) =
      aeval (Sum.elim z (fun i => star (z i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;> simp [conjugateSubstitution, z, sub_eq_add_neg]
  exact DFunLike.congr_fun h' p

/-- Complex polynomials in independent z and w are determined by
their values on w = conjugate z. -/
theorem polynomial_zero_of_conjugate_slice (p : PairedPolynomial X)
    (h : ∀ z : X → ℂ, eval (Sum.elim z (fun i => star (z i))) p = 0) : p = 0 := by
  have hq : conjugateSubstitution p = 0 :=
    polynomial_zero_of_real_slice _ (fun r => (eval_conjugateSubstitution r p).trans (h _))
  have hi := DFunLike.congr_fun (conjugateSubstitution_left_inverse (X := X)) p
  change conjugateSubstitutionInv (conjugateSubstitution p) = p at hi
  simpa only [hq, map_zero] using hi.symm

#print axioms Vienna35.polynomial_zero_of_conjugate_slice
end Vienna35
