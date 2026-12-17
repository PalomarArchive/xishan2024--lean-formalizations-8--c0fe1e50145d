module
public import Vienna14.PenaltyDetPolynomial
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators Matrix

def polynomialOfVector {R : Type*} [Semiring R] {n : ℕ} (x : Fin n → R) : Polynomial R :=
  ∑ i, Polynomial.monomial i.val (x i)

theorem polynomialOfVector_coeff {R : Type*} [Semiring R] {n : ℕ}
    (x : Fin n → R) (i : Fin n) : (polynomialOfVector x).coeff i.val = x i := by
  classical
  unfold polynomialOfVector
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hj' : j.val ≠ i.val := fun he => hj (Fin.ext he)
    simp [Polynomial.coeff_monomial,hj']
  · simp

theorem polynomialOfVector_natDegree_lt {R : Type*} [Semiring R] {n : ℕ}
    (hn : 0 < n) (x : Fin n → R) : (polynomialOfVector x).natDegree < n := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hn zero_lt_one)
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.isLt)

def sylvesterRow {R : Type*} [CommRing R] (a b : ℕ)
    (p q : Polynomial R) (i : Fin b ⊕ Fin a) : Polynomial R :=
  i.elim (fun k : Fin b => Polynomial.X^k.val * p) (fun k : Fin a => Polynomial.X^k.val * q)

def sylvesterMatrix {R : Type*} [CommRing R] (a b : ℕ) (p q : Polynomial R) :
    Matrix (Fin b ⊕ Fin a) (Fin b ⊕ Fin a) R :=
  fun i j => (sylvesterRow a b p q i).coeff (finSumFinEquiv j).val

theorem sylvesterMatrix_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : ℕ) (p q : Polynomial R) :
    (sylvesterMatrix a b p q).map f = sylvesterMatrix a b (p.map f) (q.map f) := by
  ext i j
  change f ((sylvesterRow a b p q i).coeff _) = (sylvesterRow a b _ _ i).coeff _
  rw [← Polynomial.coeff_map]
  rcases i with i|i <;> simp [sylvesterRow]

theorem sylvesterMatrix_vecMul_coeff {R : Type*} [CommRing R]
    (a b : ℕ) (p q : Polynomial R) (v : Fin b ⊕ Fin a → R) (j : Fin b ⊕ Fin a) :
    (v ᵥ* sylvesterMatrix a b p q) j =
      (polynomialOfVector (v ∘ Sum.inl)*p + polynomialOfVector (v ∘ Sum.inr)*q).coeff
        (finSumFinEquiv j).val := by
  classical
  have he : ((∑ i, Polynomial.C (v i) * sylvesterRow a b p q i) : Polynomial R) =
      polynomialOfVector (v ∘ Sum.inl)*p + polynomialOfVector (v ∘ Sum.inr)*q := by
    rw [Fintype.sum_sum_type,polynomialOfVector,polynomialOfVector,Finset.sum_mul,Finset.sum_mul]
    simp only [sylvesterRow,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Polynomial.C_mul_X_pow_eq_monomial,
      ← mul_assoc]
  rw [← he,Polynomial.finsetSum_coeff]
  simp only [Matrix.vecMul,dotProduct,sylvesterMatrix,Polynomial.coeff_C_mul]

theorem sylvesterMatrix_det_ne_zero_of_coprime {R : Type*} [Field R]
    (p q : Polynomial R) (hp : p ≠ 0) (hab : IsCoprime p q) :
    (sylvesterMatrix p.natDegree q.natDegree p q).det ≠ 0 := by
  classical
  let a := p.natDegree
  let b := q.natDegree
  intro hdet
  obtain ⟨v,hv,hv0⟩ := (Matrix.exists_vecMul_eq_zero_iff).mpr hdet
  let A := polynomialOfVector (v ∘ Sum.inl)
  let B := polynomialOfVector (v ∘ Sum.inr)
  have hab0 : A*p+B*q = 0 := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < b+a
    · let j := (finSumFinEquiv : Fin b ⊕ Fin a ≃ Fin (b+a)).symm ⟨n,hn⟩
      have H := sylvesterMatrix_vecMul_coeff a b p q v j
      rw [hv0] at H
      exact (by simpa only [j,Equiv.apply_symm_apply,Pi.zero_apply] using H.symm)
    · rw [Polynomial.coeff_add]
      have hA : (A*p).coeff n = 0 := by
        by_cases hb : 0 < b
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have H := (Polynomial.natDegree_mul_le (p := A) (q := p)).trans_lt
            (Nat.add_lt_add_right (polynomialOfVector_natDegree_lt hb (v ∘ Sum.inl)) a)
          exact H.trans_le (le_of_not_gt hn)
        · have hb0 : b = 0 := by omega
          have hA0 : A = 0 := by
            let _ : IsEmpty (Fin b) := ⟨fun i => by have := i.isLt; omega⟩
            simp [A,polynomialOfVector]
          simp [hA0]
      have hB : (B*q).coeff n = 0 := by
        by_cases ha : 0 < a
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have H := (Polynomial.natDegree_mul_le (p := B) (q := q)).trans_lt
            (Nat.add_lt_add_right (polynomialOfVector_natDegree_lt ha (v ∘ Sum.inr)) b)
          exact H.trans_le (by omega)
        · have ha0 : a = 0 := by omega
          have hB0 : B = 0 := by
            let _ : IsEmpty (Fin a) := ⟨fun i => by have := i.isLt; omega⟩
            simp [B,polynomialOfVector]
          simp [hB0]
      rw [hA,hB,add_zero]
  have hB0 : B = 0 := by
    by_contra hnz
    have hd : p ∣ B*q := ⟨-A, by linear_combination hab0⟩
    have hd' : p ∣ B := hab.dvd_of_dvd_mul_right hd
    have hdeg := Polynomial.natDegree_le_of_dvd hd' hnz
    by_cases ha : 0 < a
    · exact (not_le_of_gt (polynomialOfVector_natDegree_lt ha (v ∘ Sum.inr))) hdeg
    · have ha0 : a = 0 := by omega
      apply hnz
      let _ : IsEmpty (Fin a) := ⟨fun i => by have := i.isLt; omega⟩
      simp [B,polynomialOfVector]
  have hA0 : A = 0 := by
    rw [hB0,zero_mul,add_zero,mul_eq_zero] at hab0
    exact hab0.resolve_right hp
  apply hv
  funext i
  rcases i with i|i
  · have h := congrArg (fun P : Polynomial R => P.coeff i.val) hA0
    simpa [A,polynomialOfVector_coeff] using h
  · have h := congrArg (fun P : Polynomial R => P.coeff i.val) hB0
    simpa [B,polynomialOfVector_coeff] using h

theorem sylvesterMatrix_det_zero_of_common_root {R K : Type*} [Field R] [Field K]
    [Algebra R K] (a b : ℕ) (hab : 0 < a+b) (p q : Polynomial R)
    (hpd : p.natDegree ≤ a) (hqd : q.natDegree ≤ b) (x : K)
    (hp : Polynomial.aeval x p = 0) (hq : Polynomial.aeval x q = 0) :
    (sylvesterMatrix a b p q).det = 0 := by
  classical
  have hz : (algebraMap R K) (sylvesterMatrix a b p q).det = 0 := by
    rw [RingHom.map_det]
    change ((sylvesterMatrix a b p q).map (algebraMap R K)).det = 0
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    let v : Fin b ⊕ Fin a → K := fun j => x ^ (finSumFinEquiv j).val
    let j₀ := (finSumFinEquiv : Fin b ⊕ Fin a ≃ Fin (b+a)).symm ⟨0,by omega⟩
    have hv : v ≠ 0 := by
      intro h
      have H := congrFun h j₀
      simp [v,j₀] at H
    refine ⟨v,hv,?_⟩
    ext i
    change (∑ j, (algebraMap R K) ((sylvesterRow a b p q i).coeff (finSumFinEquiv j).val) *
      x^(finSumFinEquiv j).val) = 0
    have hrow : (sylvesterRow a b p q i).natDegree < b+a := by
      rcases i with i|i
      · apply Polynomial.natDegree_mul_le.trans_lt
        rw [Polynomial.natDegree_X_pow]
        have hi := i.isLt
        omega
      · apply Polynomial.natDegree_mul_le.trans_lt
        rw [Polynomial.natDegree_X_pow]
        have hi := i.isLt
        omega
    rw [Equiv.sum_comp (finSumFinEquiv : Fin b ⊕ Fin a ≃ Fin (b+a))
      (fun j => (algebraMap R K) ((sylvesterRow a b p q i).coeff j.val) * x^j.val),
      Fin.sum_univ_eq_sum_range (fun j => (algebraMap R K) ((sylvesterRow a b p q i).coeff j) * x^j)]
    have he : Polynomial.eval₂ (algebraMap R K) x (sylvesterRow a b p q i) = 0 := by
      change (Polynomial.aeval x) (sylvesterRow a b p q i) = 0
      rcases i with i|i <;> simp [sylvesterRow,hp,hq]
    have H := congrArg (Polynomial.eval₂RingHom (algebraMap R K) x)
      ((sylvesterRow a b p q i).as_sum_range' (b+a) hrow)
    rw [map_sum] at H
    change Polynomial.eval₂ (algebraMap R K) x (sylvesterRow a b p q i) =
      (∑ j ∈ Finset.range (b+a), Polynomial.eval₂ (algebraMap R K) x
        (Polynomial.monomial j ((sylvesterRow a b p q i).coeff j))) at H
    simp only [Polynomial.eval₂_monomial,he] at H
    exact H.symm
  exact (algebraMap R K).injective (by simpa using hz)

end Vienna14

#print axioms Vienna14.sylvesterMatrix_det_ne_zero_of_coprime
#print axioms Vienna14.sylvesterMatrix_det_zero_of_common_root
