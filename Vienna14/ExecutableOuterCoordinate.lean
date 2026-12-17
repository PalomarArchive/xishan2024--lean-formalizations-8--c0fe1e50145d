module
public import Vienna14.ExecutableRationalCramer
public import Vienna14.ExecutableCodeObjective
public import Vienna14.RationalPowerCoordinates
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial Matrix
open scoped Matrix BigOperators

def executableCriticalRelation {M : ℕ} (H : RatMvTable (Fin M))
    (d U : ℕ) (i : Fin M) : RatMvTable (Fin M) :=
  ratMvAdd (ratMvConst (ratPolyConst 1))
    (ratMvMul (ratMvConst (ratPolyConst ((U:ℚ)/(d:ℚ)))) (ratMvDerivative H i))

def executableWeightedVariable (M d : ℕ) : RatMvTable (Fin M) :=
  ratMvFinSum fun i => ratMvMul
    (ratMvConst (ratPolyConst ((4*((d-1:ℕ):ℚ)+1)^i.val))) (ratMvX i)

theorem executableCriticalRelation_agrees {M : ℕ} {H : RatMvTable (Fin M)}
    {P : MvPolynomial (Fin M) ℚ[X]} (h : H.Agrees P) (d U : ℕ) (i : Fin M) :
    (executableCriticalRelation H d U i).Agrees
      (1 + MvPolynomial.C (Polynomial.C ((U:ℚ)/(d:ℚ))) * pderiv i P) := by
  apply ratMvAdd_agrees
  · simpa using (ratMvConst_agrees (ι := Fin M) (ratPolyConst 1))
  · exact ratMvMul_agrees (by simpa using (ratMvConst_agrees (ι := Fin M) (ratPolyConst ((U:ℚ)/(d:ℚ)))))
      (ratMvDerivative_agrees h i)

theorem executableWeightedVariable_agrees (M d : ℕ) :
    (executableWeightedVariable M d).Agrees
      (MvPolynomial.map Polynomial.C (ratWeightedVariable (M := M) (4*((d-1:ℕ):ℚ)+1))) := by
  simp only [executableWeightedVariable,ratWeightedVariable,map_sum,map_mul,MvPolynomial.map_C,MvPolynomial.map_X]
  apply ratMvFinSum_agrees
  intro i
  exact ratMvMul_agrees (by simpa using (ratMvConst_agrees (ι := Fin M)
    (ratPolyConst ((4*((d-1:ℕ):ℚ)+1)^i.val)))) (ratMvX_agrees i)

theorem zeroBoundedMonomial {M q : ℕ} (hq : 0 < q) :
    boundedMonomial q (fun _ : Fin M => (⟨0,hq⟩ : Fin q)) = 0 := by
  ext i
  rfl

theorem executableReductionLinear_cast {M q : ℕ} (hq : 0 < q)
    (g : Fin M → RatMvTable (Fin M)) (hg : ∀ i, (g i).Bounded q)
    (G : Fin M → MvPolynomial (Fin M) ℚ[X]) (hG : ∀ i, (G i).totalDegree < q)
    (hgg : ∀ i, (g i).Agrees (G i))
    (W : RatMvTable (Fin M)) (P : MvPolynomial (Fin M) ℚ[X]) (hW : W.Agrees P)
    (φ : ℚ[X] →+* ℝ)
    (hφ : ∀ i, (MvPolynomial.map φ (G i)).totalDegree < q)
    (b : Fin M → Fin q) :
    φ (executableReductionMatrix q g hg W (fun _ => ⟨0,hq⟩) b) =
      reductionCoordinateLinear q (fun i => MvPolynomial.map φ (G i)) hφ b (MvPolynomial.map φ P) := by
  rw [executableReductionMatrix_eq q g hg G hG hgg W P hW]
  rw [← reductionCoordinateLinear_map q G hG φ hφ]
  congr 1
  unfold reductionMatrix
  rw [zeroBoundedMonomial hq]
  simp only [zero_add]
  rfl

def executableOuterCoordinatePolynomial {M : ℕ} (H : RatMvTable (Fin M))
    (d U : ℕ) (hs : 0 < d-1)
    (hg : ∀ i, (executableCriticalRelation H d U i).Bounded (d-1)) (j : Fin M) : ℚ[X] :=
  let s := d-1
  let E := executableMonomialIndex (Equiv.refl (Fin M)) s
  let W := executableWeightedVariable M d
  let f (v : RatMvTable (Fin M)) (i : Fin (s^M)) :=
    (executableReductionMatrix s (executableCriticalRelation H d U) hg v (fun _ => ⟨0,hs⟩)
      (E.symm i)).coeff 0
  executablePowerBasisPolynomial (s^M) (fun i l => f (ratMvPow W l.val) i) (f (ratMvX j))

theorem executableOuterCoordinatePolynomial_cast {M : ℕ} (Hq : MvPolynomial (Fin M) ℚ)
    (Htab : RatMvTable (Fin M)) (hH : Htab.Agrees (MvPolynomial.map Polynomial.C Hq))
    (d U : ℕ) (hd : (MvPolynomial.map (Rat.castHom ℝ) Hq).totalDegree < d-1) (hs : 0 < d-1)
    (hg : ∀ i, (executableCriticalRelation Htab d U i).Bounded (d-1))
    (hsep : ((outerWeightedCharpoly (MvPolynomial.map (Rat.castHom ℝ) Hq) d hd).map
      (Polynomial.evalRingHom (U:ℝ))).Separable) (j : Fin M) :
    (executableOuterCoordinatePolynomial Htab d U hs hg j).map (Rat.castHom ℝ) =
      outerCoordinatePolynomial (MvPolynomial.map (Rat.castHom ℝ) Hq) d hd (U:ℝ) hsep j := by
  let H := MvPolynomial.map (Rat.castHom ℝ) Hq
  let f := Rat.castHom ℝ
  let φ := f.comp (Polynomial.evalRingHom (0:ℚ))
  let g := outerCriticalRealRelations H d (U:ℝ)
  let hgr := outerCriticalRealRelations_degree H d hd (U:ℝ)
  let G (i : Fin M) := 1 + MvPolynomial.C (Polynomial.C ((U:ℚ)/(d:ℚ))) *
    pderiv i (MvPolynomial.map Polynomial.C Hq)
  have hG (i : Fin M) : (G i).totalDegree < d-1 := by
    unfold G
    apply (totalDegree_add _ _).trans_lt
    rw [max_lt_iff,totalDegree_one]
    refine ⟨hs,(totalDegree_mul _ _).trans_lt ?_⟩
    rw [totalDegree_C,zero_add]
    exact ((totalDegree_pderiv_le_ring _ i).trans (totalDegree_map_le_generic _ _)).trans_lt
      (by rwa [← totalDegree_rat_cast Hq])
  have hφC : φ.comp Polynomial.C = f := by ext a; simp [φ]
  have hcast (i : Fin M) : MvPolynomial.map φ (G i) = g i := by
    unfold G g H outerCriticalRealRelations
    simp only [map_add,map_one,map_mul,MvPolynomial.map_C,pderiv_map,MvPolynomial.map_map,hφC]
    simp [φ,f]
  let W := weightedVariablePolynomial (M := M) (4*((d-1:ℕ):ℝ)+1)
  let Wq := ratWeightedVariable (M := M) (4*((d-1:ℕ):ℚ)+1)
  let Wt := executableWeightedVariable M d
  have hW : MvPolynomial.map φ (MvPolynomial.map Polynomial.C Wq) = W := by
    rw [MvPolynomial.map_map,hφC]
    unfold W Wq
    rw [ratWeightedVariable_cast]; push_cast; rfl
  let s := d-1
  let B := s^M
  let B₀ := purePowerBasis s g hgr
  let E := executableMonomialIndex (Equiv.refl (Fin M)) s
  let B₁ := B₀.reindex E
  let Q := Ideal.Quotient.mk (purePowerIdeal s g)
  let PB := outerPowerBasis H d hd (U:ℝ) hsep
  have hdim : PB.dim = B := rfl
  let eP : Fin PB.dim ≃ Fin B := finCongr hdim
  let P₁ := PB.basis.reindex eP
  have hgen : PB.gen = Q W := rfl
  have hpowers (l : Fin B) : P₁ l = (Q W) ^ l.val := by
    rw [Module.Basis.reindex_apply,PB.basis_eq_pow,hgen]
    rfl
  let ent (V : RatMvTable (Fin M)) (i : Fin B) :=
    (executableReductionMatrix s (executableCriticalRelation Htab d U) hg V
      (fun _ => ⟨0,hs⟩) (E.symm i)).coeff 0
  let Aq : Matrix (Fin B) (Fin B) ℚ := fun i l => ent (ratMvPow Wt l.val) i
  let bq : Fin B → ℚ := fun i => ent (ratMvX j) i
  have hreduce (V : RatMvTable (Fin M)) (P : MvPolynomial (Fin M) ℚ[X]) (hv : V.Agrees P) (i : Fin B) :
      f (ent V i) = B₁.repr (Q (MvPolynomial.map φ P)) i := by
    have he : (fun k => MvPolynomial.map φ (G k)) = g := funext hcast
    have hgf (k : Fin M) : (MvPolynomial.map φ (G k)).totalDegree < s := by rw [hcast]; exact hgr _
    have hpol : f (ent V i) =
        φ (executableReductionMatrix s (executableCriticalRelation Htab d U) hg V
          (fun _ => ⟨0,hs⟩) (E.symm i)) := by simp [ent,φ,Polynomial.coeff_zero_eq_eval_zero]
    have HH (r t : Fin M → MvPolynomial (Fin M) ℝ) (ht : r = t)
        (hr : ∀ i, (r i).totalDegree < s) (htt : ∀ i, (t i).totalDegree < s) :
        reductionCoordinateLinear s r hr (E.symm i) (MvPolynomial.map φ P) =
          reductionCoordinateLinear s t htt (E.symm i) (MvPolynomial.map φ P) := by subst t; rfl
    rw [hpol,executableReductionLinear_cast hs _ hg G hG (fun k => executableCriticalRelation_agrees hH d U k)
      V P hv φ hgf,HH _ _ he _ hgr,reductionCoordinateLinear_eq_repr]
    rfl
  have hA : Aq.map f = B₁.toMatrix P₁ := by
    ext i l
    change f (ent (ratMvPow Wt l.val) i) = B₁.repr (P₁ l) i
    rw [hreduce _ _ (ratMvPow_agrees (executableWeightedVariable_agrees M d) l.val),map_pow,hW,hpowers,map_pow]
  have hu : IsUnit (Aq.map f) := by
    rw [hA,isUnit_iff_exists_inv]
    exact ⟨P₁.toMatrix B₁,by rw [Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self]⟩
  let v := Q (MvPolynomial.X j)
  have hb : (fun i => (bq i:ℝ)) = fun i => B₁.repr v i := by
    funext i
    change f (ent (ratMvX j) i) = _
    rw [hreduce _ _ (ratMvX_agrees j),MvPolynomial.map_X]
  have hx : (Aq.map f) *ᵥ (fun i => P₁.repr v i) = fun i => (bq i:ℝ) := by
    rw [hA,hb,← LinearMap.toMatrix_id_eq_basis_toMatrix,LinearMap.toMatrix_mulVec_repr]
    rfl
  have hy := executableRationalCramer_cast_solution B Aq bq _ hu hx
  change (executablePowerBasisPolynomial B Aq bq).map f =
    ∑ i : Fin PB.dim, Polynomial.monomial i.val (PB.basis.repr v i)
  ext r
  rw [Polynomial.coeff_map,Polynomial.finsetSum_coeff]
  by_cases hr : r < B
  · let k : Fin PB.dim := ⟨r,hdim ▸ hr⟩
    rw [Finset.sum_eq_single k]
    · rw [Polynomial.coeff_monomial]
      change f ((executablePowerBasisPolynomial B Aq bq).coeff (eP k)) = _
      rw [executablePowerBasisPolynomial_coeff]
      simpa [P₁,k] using congrFun hy (eP k)
    · intro l _ hl
      have hn : l.val ≠ r := fun h => hl (Fin.ext (by simpa [k] using h))
      simp [Polynomial.coeff_monomial,hn]
    · simp
  · rw [executablePowerBasisPolynomial,rationalCoeffTrunc_coeff,ite_eq_right hr,map_zero]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hn : k.val ≠ r := fun h => hr (by rw [← h,← hdim]; exact k.isLt)
    simp [Polynomial.coeff_monomial,hn]

#print axioms executableOuterCoordinatePolynomial_cast
end Vienna14
