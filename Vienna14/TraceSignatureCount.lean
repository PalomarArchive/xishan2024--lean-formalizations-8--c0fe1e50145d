module

public import Vienna14.TraceFullDiagonalization

public section

noncomputable section

open scoped BigOperators
namespace Vienna14

@[expose] def realSign (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

def realResidueValue (b : Bool) (x : RealResidueCarrier b) : ℝ := by
  cases b
  · exact x
  · exact x.re

theorem realSign_mul_pos (m : ℝ) (hm : 0 < m) (r : ℝ) :
    realSign (m*r) = realSign r := by
  unfold realSign
  have hn : m*r < 0 ↔ r < 0 := by
    constructor
    · intro h
      by_contra! hr
      exact (not_lt_of_ge (mul_nonneg hm.le hr)) h
    · intro h
      exact mul_neg_of_pos_of_neg hm h
  simp [mul_pos_iff_of_pos_left hm,hn]

theorem residueWeights_signed_sum (b : Bool) (m : ℕ) (hm : 0 < m) (q : RealResidueCarrier b) :
    (∑ i, realSign (residueWeights b m q i)) =
      if b=false then realSign (realResidueValue b q) else 0 := by
  cases b with
  | false =>
    change (∑ _ : Fin 1, realSign ((m:ℝ)*q)) = _
    have hp : (0:ℝ) < m := by exact_mod_cast hm
    simp [realResidueValue, realSign_mul_pos _ hp]
  | true =>
    change (∑ i : Fin 2, realSign (residueWeights true m q i)) = 0
    rw [Fin.sum_univ_two]
    by_cases hq : q = 0
    · simp [residueWeights,hq,realSign]
    · have hp : (0:ℝ) < 2*m := by positivity
      simp [residueWeights,hq,realSign,hp,not_lt_of_ge (le_of_lt (neg_lt_zero.mpr hp)),neg_lt_zero.mpr hp]

@[expose] def RealTraceDecomposition.formSignature {A : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype (MaximalSpectrum A)] (D : RealTraceDecomposition A) (Q : A) : ℤ :=
  ∑ j : Sigma (fun i : MaximalSpectrum A => Fin (RealResidueDim (D.tag i))),
    realSign (residueWeights (D.tag j.1) (D.m j.1) (D.residue Q j.1) j.2)

theorem RealTraceDecomposition.formSignature_eq {A : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype (MaximalSpectrum A)] (D : RealTraceDecomposition A) (Q : A) :
    D.formSignature Q = ∑ i : MaximalSpectrum A,
      if D.tag i=false then realSign (realResidueValue (D.tag i) (D.residue Q i)) else 0 := by
  classical
  rw [RealTraceDecomposition.formSignature,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  exact residueWeights_signed_sum (D.tag i) (D.m i) (D.positive i) (D.residue Q i)

theorem same_kernel_real_character {A : Type*} [CommRing A] [Algebra ℝ A] (b : Bool)
    (φ : A →ₐ[ℝ] RealResidueCarrier b) (χ : A →ₐ[ℝ] ℝ)
    (hs : Function.Surjective φ) (hk : ∀ a, φ a = 0 ↔ χ a = 0) :
    b = false ∧ ∀ a, realResidueValue b (φ a) = χ a := by
  cases b with
  | false =>
    refine ⟨rfl,fun a => ?_⟩
    have hzero : χ (a - algebraMap ℝ A (χ a)) = 0 := by simp
    have H := (hk _).mpr hzero
    change φ a = χ a
    rw [map_sub,AlgHom.commutes,sub_eq_zero] at H
    exact H
  | true =>
    obtain ⟨a,ha⟩ := hs Complex.I
    have hzero : φ (a^2+1) = 0 := by
      rw [map_add,map_pow,map_one,ha]
      rw [Complex.I_sq, neg_add_cancel]
    have H := (hk _).mp hzero
    rw [map_add,map_pow,map_one] at H
    nlinarith [sq_nonneg (χ a)]

theorem RealTraceDecomposition.real_character_exists_iff {A : Type*}
    [CommRing A] [Algebra ℝ A] (D : RealTraceDecomposition A) (Q : A) :
    (∃ χ : A →ₐ[ℝ] ℝ, 0 < χ Q) ↔ ∃ i : MaximalSpectrum A,
      D.tag i = false ∧ 0 < realResidueValue (D.tag i) (D.residue Q i) := by
  constructor
  · rintro ⟨χ,hχ⟩
    have hsχ : Function.Surjective χ := fun r => ⟨algebraMap ℝ A r,by simp⟩
    let i : MaximalSpectrum A := ⟨RingHom.ker χ, RingHom.ker_isMaximal_of_surjective χ hsχ⟩
    let φ := (Pi.evalAlgHom ℝ (fun j : MaximalSpectrum A => RealResidueCarrier (D.tag j)) i).comp D.residue
    have hφ : Function.Surjective φ := by
      intro z
      classical
      obtain ⟨a,ha⟩ := D.surj (Pi.single i z)
      exact ⟨a,by change D.residue a i = z; rw [ha,Pi.single_eq_same]⟩
    have hker : ∀ a, φ a = 0 ↔ χ a = 0 := fun a =>
      (D.ker_coord i a).trans RingHom.mem_ker
    obtain ⟨ht,hh⟩ := same_kernel_real_character (D.tag i) φ χ hφ hker
    exact ⟨i,ht,(hh Q).symm ▸ hχ⟩
  · rintro ⟨i,hi,hs⟩
    have haux {b : Bool} (hb : b = false) (φ : A →ₐ[ℝ] RealResidueCarrier b)
        (h : 0 < realResidueValue b (φ Q)) : ∃ χ : A →ₐ[ℝ] ℝ, 0 < χ Q := by
      subst b
      exact ⟨φ,h⟩
    exact haux hi ((Pi.evalAlgHom ℝ (fun j : MaximalSpectrum A => RealResidueCarrier (D.tag j)) i).comp
      D.residue) hs

theorem realSign_square_add (r : ℝ) :
    realSign (r^2)+realSign r = if 0 < r then 2 else 0 := by
  rcases lt_trichotomy r 0 with h|h|h
  · have hs := sq_pos_of_ne_zero h.ne
    simp [realSign,h,h.not_gt,hs]
  · subst r
    simp [realSign]
  · have hs := sq_pos_of_ne_zero h.ne'
    simp [realSign,h,hs]

/-- The two manuscript trace forms count positive real characters exactly:
the complex and nilpotent directions do not contribute. -/
theorem RealTraceDecomposition.square_add_signature_positive_iff {A : Type*}
    [CommRing A] [Algebra ℝ A] [Fintype (MaximalSpectrum A)]
    (D : RealTraceDecomposition A) (Q : A) :
    0 < D.formSignature (Q^2)+D.formSignature Q ↔ ∃ χ : A →ₐ[ℝ] ℝ, 0 < χ Q := by
  classical
  rw [D.formSignature_eq,D.formSignature_eq,← Finset.sum_add_distrib,D.real_character_exists_iff]
  have he (i : MaximalSpectrum A) :
      (if D.tag i = false then realSign (realResidueValue (D.tag i) (D.residue (Q^2) i)) else 0) +
      (if D.tag i = false then realSign (realResidueValue (D.tag i) (D.residue Q i)) else 0) =
      if D.tag i=false ∧ 0 < realResidueValue (D.tag i) (D.residue Q i) then (2:ℤ) else 0 := by
    by_cases hi : D.tag i=false
    · simp only [hi,ite_true,true_and,map_pow,Pi.pow_apply]
      have hv (b : Bool) (h : b=false) (r : RealResidueCarrier b) :
          realResidueValue b (r^2) = (realResidueValue b r)^2 := by subst b; rfl
      rw [hv _ hi,realSign_square_add]
    · simp [hi]
  simp_rw [he]
  constructor
  · intro h
    by_contra! hn
    have hzero : (∑ i : MaximalSpectrum A,
        if D.tag i = false ∧ 0 < realResidueValue (D.tag i) (D.residue Q i) then (2:ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact ite_eq_right (fun h => (hn i h.1).not_gt h.2)
    linarith
  · rintro ⟨i,hi,hx⟩
    have he := Finset.single_le_sum
      (f := fun i : MaximalSpectrum A => if D.tag i = false ∧
        0 < realResidueValue (D.tag i) (D.residue Q i) then (2:ℤ) else 0)
      (fun j _ => by split <;> norm_num) (Finset.mem_univ i)
    rw [ite_eq_left ⟨hi,hx⟩] at he
    exact zero_lt_two.trans_le he

#print axioms RealTraceDecomposition.square_add_signature_positive_iff

end Vienna14

