module
public import Vienna14.ExecutableOuterCoordinate
public import Vienna14.ExactRationalSpecialization
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial

def executableSymbolicOuterRelation {M : ℕ} (H : RatMvTable (Fin M))
    (d : ℕ) (i : Fin M) : RatMvTable (Fin M) :=
  ratMvAdd (ratMvConst (ratPolyConst 1))
    (ratMvMul (ratMvConst (ratPolyMul (ratPolyConst (1/(d:ℚ))) ratPolyVariable))
      (ratMvDerivative H i))

theorem executableSymbolicOuterRelation_agrees {M : ℕ} {H : RatMvTable (Fin M)}
    {P : MvPolynomial (Fin M) ℚ} (h : H.Agrees (MvPolynomial.map Polynomial.C P))
    (d : ℕ) (i : Fin M) :
    (executableSymbolicOuterRelation H d i).Agrees (ratOuterRelations P d i) := by
  unfold executableSymbolicOuterRelation ratOuterRelations
  rw [← pderiv_map,← ratPolyVariable_eq,← ratPolyConst_eq (1/(d:ℚ)),← ratPolyMul_eq]
  exact ratMvAdd_agrees (by simpa using (ratMvConst_agrees (ι := Fin M) (ratPolyConst 1)))
    (ratMvMul_agrees (ratMvConst_agrees _) (ratMvDerivative_agrees h i))

theorem executableSymbolicOuterRelation_bounded {M : ℕ} {H : RatMvTable (Fin M)}
    {P : MvPolynomial (Fin M) ℚ} (h : H.Agrees (MvPolynomial.map Polynomial.C P))
    (d : ℕ) (hd : P.totalDegree < d-1) : ∀ i, (executableSymbolicOuterRelation H d i).Bounded (d-1) :=
  fun i => RatMvTable.bounded_of_agrees (executableSymbolicOuterRelation_agrees h d i)
    (ratOuterRelations_degree P d hd i)

/-- q(U,Z) before specialization, or the height characteristic
polynomial before swapping the two variables, depending on W. -/
def executableOuterCharpolyTable {M : ℕ} (H W : RatMvTable (Fin M))
    (d : ℕ) (hg : ∀ i, (executableSymbolicOuterRelation H d i).Bounded (d-1)) : RatBiTable :=
  let s := d-1
  let E := executableMonomialIndex (Equiv.refl (Fin M)) s
  ratBiTableCharpoly (s^M) (fun i j =>
    executableReductionMatrix s (executableSymbolicOuterRelation H d) hg W (E.symm i) (E.symm j))

theorem executableOuterCharpolyTable_decode {M : ℕ} {H W : RatMvTable (Fin M)}
    {P Q : MvPolynomial (Fin M) ℚ}
    (hH : H.Agrees (MvPolynomial.map Polynomial.C P))
    (hW : W.Agrees (MvPolynomial.map Polynomial.C Q))
    (d : ℕ) (hd : P.totalDegree < d-1)
    (hg : ∀ i, (executableSymbolicOuterRelation H d i).Bounded (d-1)) :
    (executableOuterCharpolyTable H W d hg).decode = (ratOuterMultiplicationMatrix P Q d hd).charpoly := by
  unfold executableOuterCharpolyTable
  rw [ratBiTableCharpoly_decode]
  let E := executableMonomialIndex (Equiv.refl (Fin M)) (d-1)
  have he : Matrix.of (fun i j =>
      executableReductionMatrix (d-1) (executableSymbolicOuterRelation H d) hg W (E.symm i) (E.symm j)) =
      Matrix.reindex E E (ratOuterMultiplicationMatrix P Q d hd) := by
    apply Matrix.ext
    intro i j
    change executableReductionMatrix (d-1) (executableSymbolicOuterRelation H d) hg W (E.symm i) (E.symm j) =
      reductionMatrix (d-1) (ratOuterRelations P d) (ratOuterRelations_degree P d hd)
        (MvPolynomial.map Polynomial.C Q) (E.symm i) (E.symm j)
    exact executableReductionMatrix_eq _ _ hg _ _ (executableSymbolicOuterRelation_agrees hH d)
      W _ hW _ _
  rw [he,Matrix.charpoly_reindex]

def specializeOuterTable (P : RatBiTable) (u : ℚ) : ℚ[X] :=
  rationalCoeffTrunc P.count (fun i => (P.raw i).eval u)

theorem specializeOuterTable_eq (P : RatBiTable) (u : ℚ) :
    specializeOuterTable P u = P.decode.map (Polynomial.evalRingHom u) := by
  ext i
  rw [specializeOuterTable,rationalCoeffTrunc_coeff,Polynomial.coeff_map,RatBiTable.decode_coeff]
  by_cases hi : i < P.count <;> simp [hi,RatBiTable.coeff]

def executableOuterSpecialization {M : ℕ} (H : RatMvTable (Fin M))
    (d : ℕ) (hg : ∀ i, (executableSymbolicOuterRelation H d i).Bounded (d-1)) (u : ℕ) : ℚ[X] :=
  specializeOuterTable (executableOuterCharpolyTable H (executableWeightedVariable M d) d hg) u

theorem executableOuterSpecialization_cast {M : ℕ} {H : RatMvTable (Fin M)}
    {P : MvPolynomial (Fin M) ℚ}
    (hH : H.Agrees (MvPolynomial.map Polynomial.C P))
    (d : ℕ) (hd : P.totalDegree < d-1)
    (hg : ∀ i, (executableSymbolicOuterRelation H d i).Bounded (d-1))
    (hr : (MvPolynomial.map (Rat.castHom ℝ) P).totalDegree < d-1) (u : ℕ) :
    (executableOuterSpecialization H d hg u).map (Rat.castHom ℝ) =
      (outerWeightedCharpoly (MvPolynomial.map (Rat.castHom ℝ) P) d hr).map
        (Polynomial.evalRingHom (u:ℝ)) := by
  unfold executableOuterSpecialization
  rw [specializeOuterTable_eq,executableOuterCharpolyTable_decode hH (executableWeightedVariable_agrees M d) d hd]
  exact ratSpecializeOuter_cast P d hd hr u

theorem executableOuterHeight_from_table {M : ℕ} {H : RatMvTable (Fin M)}
    {P : MvPolynomial (Fin M) ℚ}
    (hH : H.Agrees (MvPolynomial.map Polynomial.C P)) (d : ℕ) (hd : P.totalDegree < d-1)
    (hg : ∀ i, (executableSymbolicOuterRelation H d i).Bounded (d-1)) :
    swapPolynomial (executableOuterCharpolyTable H H d hg).decode =
      ratOuterHeightPolynomial P d hd := by
  rw [executableOuterCharpolyTable_decode hH hH d hd]
  rfl

#print axioms executableOuterSpecialization_cast
#print axioms executableOuterHeight_from_table
end Vienna14
