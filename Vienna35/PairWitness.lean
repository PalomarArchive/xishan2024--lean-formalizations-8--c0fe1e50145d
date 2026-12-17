module
public import Vienna35.ReplicaIntegrand
public import Vienna35.Witness

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

theorem sum_fintype_irrel {X R : Type*} [AddCommMonoid R] (a b : Fintype X) (f : X → R) :
    (∑ i ∈ @Finset.univ X a, f i) = ∑ i ∈ @Finset.univ X b, f i := by
  rw [Subsingleton.elim a b]

def configPair {S A : Type*} : ((S → A) × (S → A)) ≃ (S → Bool → A) where
  toFun w s b := if b then w.2 s else w.1 s
  invFun w := (fun s => w s false, fun s => w s true)
  left_inv w := by rcases w with ⟨a,b⟩; simp
  right_inv w := by funext s b; cases b <;> simp

theorem expectation_sitePermutation {S I A : Type*} [Fintype S] [Fintype I] [Fintype A]
    (p : S → Equiv.Perm I) (v : (S → I → A) → ℂ) :
    matrixExpectation (complexSitePerm p) v =
      ∑ w, star (v w) * v (fun s i => w s (p s i)) := by
  simp [matrixExpectation, Matrix.mulVec, dotProduct, complexSitePerm_apply, ite_mul]

theorem pair_swap_coefficient {n d : ℕ} (v : Config n d → ℂ) (S : halfCuts n) :
    matrixExpectation (complexSitePerm (blockPerm false true
      (fun (T : halfCuts n) i => i ∈ T.1) (some S))) (twoCopies v) =
      swapExpectation (v ∘ (cutEquiv S.1).symm) := by
  simp only [matrixExpectation, Matrix.mulVec, dotProduct, complexSitePerm_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let e := ((cutEquiv (d := d) S.1).symm.prodCongr (cutEquiv (d := d) S.1).symm).trans configPair
  rw [← Equiv.sum_comp e]
  simp only [swapExpectation, Fintype.sum_prod_type]
  let f := v ∘ (cutEquiv S.1).symm
  have hsw (u w : LocalConfig d S.1 × ComplementConfig d S.1) (b : Bool) :
      (fun i => e (u,w) i (blockPerm false true
          (fun (T : halfCuts n) j => j ∈ T.1) (some S) i b)) =
        (cutEquiv S.1).symm (if b then (u.1,w.2) else (w.1,u.2)) := by
    funext i
    cases b <;> by_cases hi : i ∈ S.1 <;>
       simp [e, blockPerm, configPair, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  calc
    _ = ∑ a : LocalConfig d S.1, ∑ b : ComplementConfig d S.1,
        ∑ c : LocalConfig d S.1, ∑ z : ComplementConfig d S.1,
          star (f (a,b)) * star (f (c,z)) * f (c,b) * f (a,z) := by
      simp only [twoCopies, star_mul, f, Function.comp_apply]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro z _
      rw [hsw (a,b) (c,z) false, hsw (a,b) (c,z) true]
      simp [e,configPair]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm


theorem expectation_sum {X T : Type*} [Fintype X] [Fintype T]
    (M : T → Matrix X X ℂ) (v : X → ℂ) :
    matrixExpectation (∑ j, M j) v = ∑ j, matrixExpectation (M j) v := by
  simp only [matrixExpectation, Matrix.mulVec, dotProduct, Matrix.sum_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ x, ∑ i, ∑ y, star (v x) * (M i x y * v y) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem unit_pair_identity {n d : ℕ} (v : Config n d → ℂ) (hv : IsUnitState v) :
    matrixExpectation (1 : Matrix (Fin n → Bool → Fin d) (Fin n → Bool → Fin d) ℂ)
      (twoCopies v) = 1 := by
  simp only [matrixExpectation, Matrix.one_mulVec]
  rw [← Equiv.sum_comp (configPair (S := Fin n) (A := Fin d))]
  simp only [Fintype.sum_prod_type, configPair, twoCopies, Equiv.coe_fn_mk, Bool.false_eq_true,
    ite_false, ite_true, star_mul]
  conv_lhs =>
    enter [2, x]
    conv =>
      enter [2, y]
      rw [show star (v y) * star (v x) * (v x * v y) =
        (Complex.normSq (v x) : ℂ) * (Complex.normSq (v y) : ℂ) by
          simp_rw [Complex.normSq_eq_conj_mul_self]; change star (v y) * star (v x) * (v x * v y) =
            (star (v x) * v x) * (star (v y) * v y); ring]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hu : (∑ x, (Complex.normSq (v x) : ℂ)) = 1 := by
    have hr : (∑ x, Complex.normSq (v x)) = 1 := by
      exact (sum_fintype_irrel _ _ (fun x => Complex.normSq (v x))).trans hv
    exact_mod_cast hr
  rw [hu, mul_one]

theorem pair_expectation_smul {X : Type*} [Fintype X] (c : ℂ)
    (M : Matrix X X ℂ) (v : X → ℂ) :
    matrixExpectation (c • M) v = c * matrixExpectation M v := by
  simp only [matrixExpectation, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem normalized_pair_witness {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (v : Config n d → ℂ) (hv : IsUnitState v) :
    matrixExpectation
      ((((localDim n d / (cutCount n * (localDim n d - 1)) : ℝ) : ℂ)) •
        blockMatrix (A := Fin d) (cutCount n : ℂ) false true
          (fun (T : halfCuts n) j => j ∈ T.1)) (twoCopies v) = (witness v : ℂ) := by
  unfold blockMatrix
  rw [pair_expectation_smul]
  rw [← one_smul ℂ (∑ S : halfCuts n, complexSitePerm (blockPerm false true
    (fun (T : halfCuts n) j => j ∈ T.1) (some S)))]
  rw [expectation_sub_smul, pair_expectation_smul, expectation_sum]
  have hu := unit_pair_identity (n := n) (d := d) v hv
  simp only [matrixExpectation, Matrix.one_mulVec] at hu ⊢
  rw [hu]
  simp only [mul_one, one_mul]
  have hs (S : halfCuts n) := pair_swap_coefficient (n := n) (d := d) v S
  unfold matrixExpectation at hs
  simp_rw [hs]
  have hf (S : halfCuts n) :
      ((swapExpectation (v ∘ (cutEquiv S.1).symm)).re : ℂ) =
        swapExpectation (v ∘ (cutEquiv S.1).symm) := by
    have he := cutDistance_eq_swap_deficit (by omega : 0 < d) hv S.1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv] at he
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im he
      simpa only [Complex.ofReal_im, Complex.sub_im, sub_zero] using hi
  unfold witness
  rw [← Finset.sum_attach (halfCuts n)]
  push_cast [Complex.ofReal_sum]
  simp_rw [hf]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp [cutCount, Finset.card_powersetCard]

/-- The scalar witness calculation is independent of how the finite index
type of the two-copy matrix is enumerated. -/
theorem normalized_pair_witness_enum {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (v : Config n d → ℂ) (hv : IsUnitState v) (ft : Fintype (Fin n → Bool → Fin d)) :
    @matrixExpectation (Fin n → Bool → Fin d) ft
      ((((localDim n d / (cutCount n * (localDim n d - 1)) : ℝ) : ℂ)) •
        blockMatrix (A := Fin d) (cutCount n : ℂ) false true
          (fun (T : halfCuts n) j => j ∈ T.1)) (twoCopies v) = (witness v : ℂ) := by
  have he (M : Matrix (Fin n → Bool → Fin d) (Fin n → Bool → Fin d) ℂ)
      (a b : Fintype (Fin n → Bool → Fin d)) :
      @matrixExpectation _ a M (twoCopies v) = @matrixExpectation _ b M (twoCopies v) := by
    rw [Subsingleton.elim a b]
  exact (he _ ft _).trans (normalized_pair_witness hn hd v hv)

#print axioms Vienna35.normalized_pair_witness
end
end Vienna35
