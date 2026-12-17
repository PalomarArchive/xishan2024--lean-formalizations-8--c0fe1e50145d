module
public import Vienna14.Hermitian
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix

abbrev TracelessCoord (r : ℕ) := { x : Fin (r+1) × Fin (r+1) // x ≠ (0,0) }
abbrev DescentCoord (r u : ℕ) := TracelessCoord r ⊕ (Fin u × Fin (r+1) × Bool)

/-- Upper-triangle real parts, lower-triangle imaginary parts, and all
diagonal real parts except (0,0). These determine a traceless Hermitian matrix. -/
def hermitianCoord {r : ℕ} (H : Square (r+1)) (i : TracelessCoord r) : ℝ :=
  if i.val.1 ≤ i.val.2 then (H i.val.1 i.val.2).re else (H i.val.2 i.val.1).im

theorem hermitianCoord_zero {r : ℕ} (H : Square (r+1))
    (hH : Hᴴ = H) (htr : H.trace = 0)
    (h : ∀ i, hermitianCoord H i = 0) : H = 0 := by
  have hsym (a b : Fin (r+1)) : (starRingEnd ℂ) (H b a) = H a b :=
    congrArg (fun A : Square (r+1) => A a b) hH
  have hout (a b : Fin (r+1)) (hab : a < b) : H a b = 0 := by
    apply Complex.ext
    · simpa [hermitianCoord, hab.le] using h ⟨(a,b), fun he => hab.ne (congrArg Prod.fst he |>.trans
        (congrArg Prod.snd he).symm)⟩
    · simpa [hermitianCoord, not_le_of_gt hab] using h ⟨(b,a),
        fun he => hab.ne (congrArg Prod.snd he |>.trans (congrArg Prod.fst he).symm)⟩
  have hdiag (a : Fin (r+1)) (ha : a ≠ 0) : H a a = 0 := by
    apply Complex.ext
    · simpa [hermitianCoord] using h ⟨(a,a), fun he => ha (congrArg Prod.fst he)⟩
    · have hi := congrArg Complex.im (hsym a a)
      simp only [Complex.conj_im] at hi
      change (H a a).im = 0
      linarith
  have h0 : H 0 0 = 0 := by
    change (∑ a : Fin (r+1), H a a) = 0 at htr
    rw [Finset.sum_eq_single (0 : Fin (r+1))] at htr
    · exact htr
    · exact fun a _ ha => hdiag a ha
    · simp
  ext a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hout a b hab
  · by_cases ha : a = 0
    · simpa [ha] using h0
    · exact hdiag a ha
  · rw [← hsym a b, hout b a hba, map_zero]
    rfl

private theorem descentCoord_count (r u : ℕ) :
    Fintype.card (DescentCoord r u) = (r+1)*(r+1)-1 + 2*(r+1)*u := by
  classical
  simp only [DescentCoord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  have he := Fintype.card_subtype_compl (fun x : Fin (r+1) × Fin (r+1) => x = (0,0))
  simp only [Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_fin] at he
  rw [show Fintype.card (TracelessCoord r) = (r+1)*(r+1)-1 from he]
  congr 1
  ring

/-- The real linear count at the heart of the high-rank argument: the
traceless Hermitian block costs r²-1 real coordinates, not r². -/
theorem exists_descent_coefficients {m r u : ℕ}
    (K : Fin m → Square (r+1))
    (C : Fin m → Frame u (r+1))
    (hK : ∀ j, (K j)ᴴ = K j) (htr : ∀ j, (K j).trace = 0)
    (hcount : (r+1)*(r+1)-1 + 2*(r+1)*u < m) :
    ∃ a : Fin m → ℝ, a ≠ 0 ∧
      (∑ j, (a j : ℂ) • K j) = 0 ∧ (∑ j, (a j : ℂ) • C j) = 0 := by
  classical
  let v (j : Fin m) : DescentCoord r u → ℝ
    | .inl i => hermitianCoord (K j) i
    | .inr (a,b,e) => if e then (C j a b).re else (C j a b).im
  have hli : ¬ LinearIndependent ℝ v := by
    intro hi
    apply (not_le_of_gt hcount)
    simpa only [Module.finrank_pi, Fintype.card_fin, descentCoord_count]
      using hi.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff] at hli
  push Not at hli
  obtain ⟨a, ha, j, hj⟩ := hli
  have hv (x : DescentCoord r u) : (∑ j, a j * v j x) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      using congrFun ha x
  have hKsum : (∑ j, (a j : ℂ) • K j)ᴴ = (∑ j, (a j : ℂ) • K j) := by
    rw [← Matrix.conjTransposeAddEquiv_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((a j : ℂ) • K j)ᴴ = _
    rw [Matrix.conjTranspose_smul, hK j]
    change (starRingEnd ℂ) (↑(a j) : ℂ) • K j = _
    rw [Complex.conj_ofReal]
  refine ⟨a, fun h => hj (congrFun h j), hermitianCoord_zero _ hKsum ?_ ?_, ?_⟩
  · simp [Matrix.trace_sum, Matrix.trace_smul, htr]
  · intro i
    have hV := hv (.inl i)
    by_cases hi : i.val.1 ≤ i.val.2
    · simp only [v, hermitianCoord, hi, ite_true] at hV ⊢
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      change Complex.reLm (∑ j, (↑(a j) : ℂ) * K j i.val.1 i.val.2) = 0
      simpa [map_sum, Complex.mul_re] using hV
    · simp only [v, hermitianCoord, hi, ite_false] at hV ⊢
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      change Complex.imLm (∑ j, (↑(a j) : ℂ) * K j i.val.2 i.val.1) = 0
      simpa [map_sum, Complex.mul_im] using hV
  · ext i j
    apply Complex.ext
    · have hV := hv (.inr (i,j,true))
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Complex.zero_re]
      change Complex.reLm (∑ j', (↑(a j') : ℂ) * C j' i j) = 0
      simpa [v, map_sum, Complex.mul_re] using hV
    · have hV := hv (.inr (i,j,false))
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Complex.zero_im]
      change Complex.imLm (∑ j', (↑(a j') : ℂ) * C j' i j) = 0
      simpa [v, map_sum, Complex.mul_im] using hV

/-- Convert the stated compression bound into the strict linear
dimension inequality. The loss of one is the trace constraint. -/
theorem descent_count_lt_of_compression_bound {r h b m : ℕ}
    (hr : r + 1 ≤ b) (hb : b ≤ h) (hm : b * (2*h-b) ≤ m) :
    (r+1)*(r+1)-1 + 2*(r+1)*(h-(r+1)) < m := by
  have h1 : 1 ≤ (r+1)*(r+1) := by nlinarith
  have h2 : r+1 ≤ h := hr.trans hb
  have h3 : b ≤ 2*h := by omega
  zify [h1, h2, h3] at hm ⊢
  have hr' : (r : ℤ) + 1 ≤ b := by exact_mod_cast hr
  have hb' : (b : ℤ) ≤ h := by exact_mod_cast hb
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤
    2*(h : ℤ) - b - (r+1) by omega)]

theorem exists_descent_coefficients_of_compression_bound {m r h b : ℕ}
    (K : Fin m → Square (r+1))
    (C : Fin m → Frame (h-(r+1)) (r+1))
    (hK : ∀ j, (K j)ᴴ = K j) (htr : ∀ j, (K j).trace = 0)
    (hr : r + 1 ≤ b) (hb : b ≤ h) (hm : b * (2*h-b) ≤ m) :
    ∃ a : Fin m → ℝ, a ≠ 0 ∧
      (∑ j, (a j : ℂ) • K j) = 0 ∧ (∑ j, (a j : ℂ) • C j) = 0 :=
  exists_descent_coefficients K C hK htr (descent_count_lt_of_compression_bound hr hb hm)

end Vienna14
#print axioms Vienna14.exists_descent_coefficients
#print axioms Vienna14.exists_descent_coefficients_of_compression_bound

