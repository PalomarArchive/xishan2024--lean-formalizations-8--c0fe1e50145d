module
public import Vienna14.ManuscriptRoundedBound
public import Vienna14.RankTwoErrorGuarantee
public import Vienna14.ManyErrorExact
@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix
noncomputable section

def errorCoordinates {n e : ℕ} (A : Fin e → Square n) (i : ErrorCoord n e) : ℝ :=
  if i.2.2.2 then (A i.1 i.2.1 i.2.2.1).im else (A i.1 i.2.1 i.2.2.1).re

theorem coordinatesToErrors_errorCoordinates {n e : ℕ} (A : Fin e → Square n) :
    coordinatesToErrors (errorCoordinates A) = A := by
  funext j
  ext i l
  rfl

/-- Exact worst-case dimension over independent tuples, equivalently all
e-dimensional error spaces; the attaining tuple is also independent. -/
def ExactDimensionalGuarantee (n e k : ℕ) : Prop :=
  (∀ a : Fin e → Square n, LinearIndependent ℂ a →
    ∃ X : Frame n k, Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range a))) ∧
  ∃ a : Fin e → Square n, LinearIndependent ℂ a ∧
    ∀ (j : ℕ) (X : Frame n j), Isometry X →
      Corrects X (Submodule.span ℂ (Set.range a)) → j ≤ k

theorem ExactGuaranteedCode.dimension_exact {n e k : ℕ}
    (h : ExactGuaranteedCode n e k) : ExactDimensionalGuarantee n e k :=
  ⟨fun a _ => h.1 a,h.2⟩

theorem exists_smaller_correcting_frame {n j k : ℕ} {E : Submodule ℂ (Square n)}
    (X : Frame n j) (hX : Isometry X) (hc : Corrects X E) (hkj : k ≤ j) :
    ∃ Y : Frame n k, Isometry Y ∧ Corrects Y E := by
  obtain ⟨U,hU⟩ := exists_isometry_of_fin_le hkj
  refine ⟨X*U,?_,?_⟩
  · change (X*U)ᴴ * (X*U) = 1
    rw [Matrix.conjTranspose_mul]
    have he : (Uᴴ*Xᴴ)*(X*U) = Uᴴ*(Xᴴ*X)*U := by simp only [Matrix.mul_assoc]
    rw [he,show Xᴴ*X = 1 from hX,Matrix.mul_one]
    exact hU
  · intro A hA B hB
    obtain ⟨z,hz⟩ := hc A hA B hB
    refine ⟨z,?_⟩
    change (X*U)ᴴ*Aᴴ*B*(X*U) = _
    rw [Matrix.conjTranspose_mul]
    have he : (Uᴴ*Xᴴ)*Aᴴ*B*(X*U) = Uᴴ*(compressedPair X A B)*U := by
      simp only [compressedPair,Matrix.mul_assoc]
    rw [he,hz,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,show Uᴴ*U = 1 from hU]

theorem manuscript_direct_exact {n e : ℕ} (he : e < n)
    (hdir : let k := blockCeil n (e*e+1); let δ := (e*e+1)*k-n
      let b := min k δ; k ≤ 2 ∨ b*(2*δ-b) ≤ e*e) :
    ExactDimensionalGuarantee n e (blockCeil n (e*e+1)) := by
  let k := blockCeil n (e*e+1)
  change ExactDimensionalGuarantee n e k
  rcases hdir with hsmall|hbound
  · have hk : 0 < k := blockCeil_pos (by omega) (by omega)
    by_cases h₁ : k = 1
    · refine ⟨fun A _ => ?_, generalBlock_upper_witness he⟩
      have h := generalBlock_adjacent_lower (show 0 < n by omega) A
      change ∃ X : Frame n (max 1 (k-1)), Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range A)) at h
      rw [h₁] at h ⊢
      exact h
    · have h₂ : k = 2 := by omega
      rw [h₂]
      exact (manuscript_k_two_exact he h₂).dimension_exact
  · exact (generalBlock_guarantee_on_compression_range he (by simpa [min_comm] using hbound)).dimension_exact

/-- In the branch k>2 the proved rounded list decides exactly between k
and k-1. Each failing factor itself supplies an attaining Gaussian-integer
model, so in any fixed order the first such factor does so as well. -/
theorem manuscript_fallback_exact {n e : ℕ} (he : e < n)
    (hlarge : 2 < blockCeil n (e*e+1)) :
    let k := blockCeil n (e*e+1)
    ∃ L : Finset (ErrorCoord n e → ℤ),
      L.card ≤ (manuscriptOuterDegree n k e (gramPolynomial n e)-1)^
        Fintype.card (ErrorCoord n e) ∧
      ((∀ v ∈ L, integerModelRationalCoefficientTest n k e v) →
        ExactDimensionalGuarantee n e k) ∧
      (∀ v ∈ L, ¬integerModelRationalCoefficientTest n k e v →
        ExactDimensionalGuarantee n e (k-1) ∧
        LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ))) ∧
        ∀ j (X : Frame n j), Isometry X →
          Corrects X (Submodule.span ℂ (Set.range (coordinatesToErrors (fun i => (v i:ℝ))))) →
          j ≤ k-1) := by
  intro k
  have hk : 0 < k := by omega
  obtain ⟨L,hcard,hind,hcorrect⟩ := universal_code_iff_manuscript_rounded_bounded_list n k e hk
  refine ⟨L,hcard,?_,?_⟩
  · intro h
    refine ⟨?_,generalBlock_upper_witness he⟩
    intro A hA
    let a := errorCoordinates A
    have hAeq : coordinatesToErrors a = A := coordinatesToErrors_errorCoordinates A
    have h := hcorrect.mpr h a (by rw [hAeq]; exact hA)
    simpa only [correctsCoordinates,hAeq] using h
  · intro v hv hfail
    let A := coordinatesToErrors (fun i => (v i:ℝ))
    have hA : LinearIndependent ℂ A := hind v hv
    have hu (j : ℕ) (X : Frame n j) (hX : Isometry X)
        (hC : Corrects X (Submodule.span ℂ (Set.range A))) : j ≤ k-1 := by
      by_contra! hn
      have H := exists_smaller_correcting_frame X hX hC (show k ≤ j by omega)
      exact hfail ((integerModelRationalCoefficientTest_iff_corrects n k e hk v).mpr H)
    refine ⟨⟨fun B _ => ?_,A,hA,hu⟩,hA,hu⟩
    have H := generalBlock_adjacent_lower (show 0 < n by omega) B
    have hh : max 1 (k-1) = k-1 := by omega
    change ∃ X : Frame n (max 1 (k-1)), Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range B)) at H
    rwa [hh] at H

abbrev binaryCodeFactor (n k e : ℕ) (v : ErrorCoord n e → ℤ) : ℕ := by
  classical
  exact if integerModelRationalCoefficientTest n k e v then 1 else 0

theorem manuscript_fallback_binary_exact {n e : ℕ} (he : e < n)
    (hlarge : 2 < blockCeil n (e*e+1)) :
    let k := blockCeil n (e*e+1)
    ∃ L : Finset (ErrorCoord n e → ℤ),
      L.card ≤ (manuscriptOuterDegree n k e (gramPolynomial n e)-1)^
        Fintype.card (ErrorCoord n e) ∧
      ExactDimensionalGuarantee n e (k-1 + ∏ v ∈ L, binaryCodeFactor n k e v) ∧
      ∀ v ∈ L, binaryCodeFactor n k e v = 0 →
        LinearIndependent ℂ (coordinatesToErrors (fun i => (v i:ℝ))) ∧
        ∀ j (X : Frame n j), Isometry X →
          Corrects X (Submodule.span ℂ (Set.range (coordinatesToErrors (fun i => (v i:ℝ))))) →
          j ≤ k-1 := by
  classical
  intro k
  obtain ⟨L,hcard,hpass,hfail⟩ := manuscript_fallback_exact he hlarge
  refine ⟨L,hcard,?_,?_⟩
  · by_cases h : ∀ v ∈ L, integerModelRationalCoefficientTest n k e v
    · have hf : (∏ v ∈ L, binaryCodeFactor n k e v) = 1 := by
        apply Finset.prod_eq_one
        intro v hv
        simp [binaryCodeFactor,h v hv]
      rw [hf,show k-1+1 = k by omega]
      exact hpass h
    · push_neg at h
      obtain ⟨v,hv,hbad⟩ := h
      have hf : (∏ v ∈ L, binaryCodeFactor n k e v) = 0 :=
        Finset.prod_eq_zero hv (by simp [binaryCodeFactor,hbad])
      rw [hf,add_zero]
      exact (hfail v hv (not_lt.mpr hbad)).1
  · intro v hv hb
    have hbad : ¬ integerModelRationalCoefficientTest n k e v := by
      intro h
      simp [binaryCodeFactor,h] at hb
    exact (hfail v hv hbad).2

theorem manuscript_many_error_exact {n e : ℕ} (hn : 0 < n) (hne : n ≤ e) (he : e ≤ n*n) :
    ExactDimensionalGuarantee n e 1 :=
  (exactGuaranteedCode_manyErrors hn hne he).dimension_exact

#print axioms manuscript_direct_exact
#print axioms manuscript_fallback_exact
#print axioms manuscript_fallback_binary_exact
#print axioms manuscript_many_error_exact
end
end Vienna14
