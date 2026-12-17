module
public import Vienna14.SymbolicCritical
public import Vienna14.ReductionSpecialization
public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators

@[expose] def reductionTraceMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (W : MvPolynomial ι R) : Matrix (ι → Fin q) (ι → Fin q) R :=
  fun a b => Matrix.trace (reductionMatrix q g hg
    (W * monomial (boundedMonomial q a + boundedMonomial q b) 1))

theorem reductionTraceMatrix_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (f : R →+* S)
    (hgf : ∀ i, (map f (g i)).totalDegree < q) (W : MvPolynomial ι R) :
    (reductionTraceMatrix q g hg W).map f =
      reductionTraceMatrix q (fun i => map f (g i)) hgf (map f W) := by
  ext a b
  simp only [Matrix.map_apply,reductionTraceMatrix]
  rw [AddMonoidHom.map_trace,reductionMatrix_map _ _ _ _ hgf,map_mul,map_monomial,map_one]

@[expose] def innerSymbolicRelations {ι : Type*} (P : MvPolynomial ι ℝ) (i : ι) :
    MvPolynomial ι (Polynomial ℝ) :=
  symbolicRelations (map Polynomial.C P) (Polynomial.C (-1 / 6) * Polynomial.X) i

@[expose] def innerSymbolicW {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) (C₁ : ℝ) :
    MvPolynomial ι (Polynomial ℝ) :=
  symbolicObjective (map Polynomial.C P) Polynomial.X (Polynomial.C C₁)

theorem innerSymbolicRelations_eval {ι : Type*} (P : MvPolynomial ι ℝ) (T : ℝ) (i : ι) :
    map (Polynomial.evalRingHom T) (innerSymbolicRelations P i) = symbolicRelations P (-(T/6)) i := by
  rw [innerSymbolicRelations,symbolicRelations,symbolicRelations,map_mul,map_C,pderiv_map]
  have hcoeff (S : MvPolynomial ι ℝ) : map (Polynomial.evalRingHom T) (map Polynomial.C S) = S := by
    rw [MvPolynomial.map_map]
    have hf : (Polynomial.evalRingHom T).comp Polynomial.C = RingHom.id ℝ := by
      ext x
      exact Polynomial.eval_C
    rw [hf,MvPolynomial.map_id]
  rw [hcoeff]
  congr 2
  simp
  ring

theorem innerSymbolicW_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) (C₁ T : ℝ) :
    map (Polynomial.evalRingHom T) (innerSymbolicW P C₁) = symbolicObjective P T C₁ := by
  have hcoeff (S : MvPolynomial ι ℝ) : map (Polynomial.evalRingHom T) (map Polynomial.C S) = S := by
    rw [MvPolynomial.map_map]
    have hf : (Polynomial.evalRingHom T).comp Polynomial.C = RingHom.id ℝ := by
      ext x
      exact Polynomial.eval_C
    rw [hf,MvPolynomial.map_id]
  simp [innerSymbolicW,symbolicObjective,hcoeff]


open MvPolynomial
open scoped BigOperators

theorem map_totalDegree_le_aux {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

theorem innerSymbolicRelations_degree {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ 4) (i : ι) :
    (innerSymbolicRelations P i).totalDegree < 5 :=
  symbolicRelations_degree (map Polynomial.C P) ((map_totalDegree_le_aux Polynomial.C P).trans hP) _ i

@[expose] def innerSymbolicTraceMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ 4) (C₁ : ℝ) (power : ℕ) :
    Matrix (ι → Fin 5) (ι → Fin 5) (Polynomial ℝ) :=
  reductionTraceMatrix 5 (innerSymbolicRelations P) (innerSymbolicRelations_degree P hP)
    (innerSymbolicW P C₁ ^ power)

theorem innerSymbolicTraceMatrix_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℝ) (hP : P.totalDegree ≤ 4) (C₁ T : ℝ) (power : ℕ) :
    (innerSymbolicTraceMatrix P hP C₁ power).map (Polynomial.evalRingHom T) =
      reductionTraceMatrix 5 (symbolicRelations P (-(T/6)))
        (symbolicRelations_degree P hP (-(T/6))) (symbolicObjective P T C₁ ^ power) := by
  have heq : (fun i => map (Polynomial.evalRingHom T) (innerSymbolicRelations P i)) =
      symbolicRelations P (-(T/6)) := funext (innerSymbolicRelations_eval P T)
  have hdeg : ∀ i, (map (Polynomial.evalRingHom T) (innerSymbolicRelations P i)).totalDegree < 5 := by
    exact fun i => (map_totalDegree_le_aux _ _).trans_lt (innerSymbolicRelations_degree P hP i)
  unfold innerSymbolicTraceMatrix
  rw [reductionTraceMatrix_map _ _ _ _ hdeg,map_pow,innerSymbolicW_eval]
  congr


#print axioms innerSymbolicTraceMatrix_eval
end Vienna14

