module
public import Vienna35.LongOddMotherFourier
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
namespace Vienna35.LongOddMother
open scoped Matrix BigOperators
open Finset

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [Field E] [Fintype E] [Algebra K E]

noncomputable def parentFrob : E ≃+* E :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic K E).toRingEquiv

theorem parentFrob_apply (a : E) : parentFrob (K:=K) a = a ^ Fintype.card K := rfl

theorem parentFrob_fixed (a : K) : parentFrob (K:=K) (algebraMap K E a) = algebraMap K E a :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic K E).commutes a

theorem parentFrob_involutive (hd : Module.finrank K E = 2) :
    Function.Involutive (parentFrob (K:=K) (E:=E)) := by
  intro a
  have hcard : Fintype.card E = Fintype.card K ^ 2 := by rw [Module.card_eq_pow_finrank (K := K),hd]
  rw [parentFrob_apply,parentFrob_apply,← pow_mul,← pow_two,← hcard]
  exact FiniteField.pow_card a

theorem parentFrob_norm (hd : Module.finrank K E = 2) (a : E) :
    algebraMap K E (Algebra.norm K a) = a * parentFrob (K:=K) a := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow,hd,parentFrob_apply, Nat.card_eq_fintype_card]
  simp [Finset.prod_range_succ]

structure OddParentParameters (K E : Type*) [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E] where
  half : ℕ
  half_pos : 0 < half
  card_eq : Fintype.card K - 1 = 2*half
  α : K
  α_nonsquare : ¬ IsSquare α
  α_power : (algebraMap K E α)^half = -1
  τ : E
  b : E
  τ_norm : τ * parentFrob (K:=K) τ = algebraMap K E α
  b_norm : b * parentFrob (K:=K) b = 2
  τ_not_fixed : τ ≠ parentFrob (K:=K) τ
  two_ne_zero : (2 : E) ≠ 0

theorem exists_oddParentParameters_at (hd : Module.finrank K E = 2) (hodd : ringChar K ≠ 2)
    (α : K) (hα : ¬ IsSquare α) : ∃ P : OddParentParameters K E, P.α = α := by
  classical
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hα ⟨0, by simp⟩
  let m := Fintype.card K / 2
  have hmpos : 0 < m := by
    have hl := Fintype.one_lt_card (α := K)
    omega
  have hm : Fintype.card K - 1 = 2*m :=
    (Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hodd)).symm
  have hp : α ^ m = -1 :=
    (FiniteField.pow_dichotomy hodd hα0).resolve_left
      (fun hf => hα ((FiniteField.isSquare_iff hodd hα0).mpr hf))
  have hαp : (algebraMap K E α)^m = -1 := by
    rw [← map_pow,hp,map_neg,map_one]
  obtain ⟨τ,hτ⟩ := FiniteField.norm_surjective K E α
  obtain ⟨b,hb⟩ := FiniteField.norm_surjective K E (2:K)
  have ht : τ * parentFrob (K:=K) τ = algebraMap K E α :=
    (parentFrob_norm hd τ).symm.trans (congrArg (algebraMap K E) hτ)
  have hbe : b * parentFrob (K:=K) b = 2 := by
    rw [← parentFrob_norm hd b,hb,map_ofNat]
  have h2base : (2:K) ≠ 0 := by
    intro h
    exact hodd (CharP.ringChar_of_prime_eq_zero Nat.prime_two h)
  have h2 : (2:E) ≠ 0 := by
    rw [← map_ofNat (algebraMap K E) 2]
    exact (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr h2base
  have htn : τ ≠ parentFrob (K:=K) τ := by
    intro h
    have htn0 : τ ≠ 0 := by
      rintro rfl
      have ha : algebraMap K E α = 0 := by simpa using ht.symm
      exact hα0 ((map_eq_zero_iff (algebraMap K E) (algebraMap K E).injective).mp ha)
    have eq : τ ^ Fintype.card K = τ := (parentFrob_apply (K:=K) τ).symm ▸ h.symm
    have hc : Fintype.card K = 2*m+1 := by omega
    rw [hc,pow_succ] at eq
    have hone : τ^(2*m) = 1 := mul_right_cancel₀ htn0 (eq.trans (one_mul _).symm)
    rw [← ht,← h,← pow_two,← pow_mul,hone] at hαp
    apply h2
    calc
      (2:E) = 1+1 := by ring
      _ = 1 + -1 := congrArg (fun t : E => 1+t) hαp
      _ = 0 := by simp
  exact ⟨⟨m,hmpos,hm,α,hα,hαp,τ,b,ht,hbe,htn,h2⟩,rfl⟩

theorem exists_oddParentParameters (hd : Module.finrank K E = 2) (hodd : ringChar K ≠ 2) :
    Nonempty (OddParentParameters K E) := by
  obtain ⟨α,hα⟩ := FiniteField.exists_nonsquare (F:=K) hodd
  obtain ⟨P,_⟩ := exists_oddParentParameters_at (E:=E) hd hodd α hα
  exact ⟨P⟩

noncomputable def OddParentParameters.matrix (P : OddParentParameters K E) :
    Matrix (Unit ⊕ Kˣ) (Unit ⊕ Kˣ) E :=
  exactBorderedParent (algebraMap K E) (parentFrob (K:=K)) (algebraMap K E P.α) P.τ P.b

theorem OddParentParameters.orthogonality (P : OddParentParameters K E) (hd : Module.finrank K E = 2) :
    P.matrix * (P.matrix.map (parentFrob (K:=K)))ᵀ = -1 :=
  exactBorderedParent_hermitian _ _ P.half P.half_pos P.card_eq _ _ _
    (parentFrob_fixed (E:=E)) (parentFrob_fixed P.α) P.α_power P.τ_norm P.two_ne_zero P.b_norm
    (parentFrob_involutive hd P.b)

theorem exactBorderedParent_entry [DecidableEq K] (i : K →+* E) (σ : E ≃+* E)
    (α τ b : E) (x y : Kˣ) :
    exactBorderedParent i σ α τ b (.inr x) (.inr y) =
      2*i y*(i y+τ*i x)/(α*(i x)^2-(i y)^2) := by
  change 2*(1+τ*(i x*i (↑y⁻¹ : K)))/(α*(i x*i (↑y⁻¹ : K))^2-1) = _
  have hi : i (↑y⁻¹ : K) = (i (y : K))⁻¹ := by simp
  rw [hi, ← div_eq_mul_inv]
  have hy : i (y : K) ≠ 0 := (map_ne_zero_iff i i.injective).mpr (Units.ne_zero y)
  have hh : α*(i x/i y)^2-1 = (α*(i x)^2-(i y)^2)/(i y)^2 := by
    field_simp
  rw [hh,div_div_eq_mul_div]
  congr 1
  field_simp

#print axioms exists_oddParentParameters
#print axioms OddParentParameters.orthogonality
#print axioms exactBorderedParent_entry
end Vienna35.LongOddMother