module
public import Vienna14.OuterHeightPolynomial
public import Vienna14.WeightedRootSeparation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators Matrix
def weightedVariablePolynomial {M : ℕ} (w : ℝ) : MvPolynomial (Fin M) ℝ :=
  ∑ i, C (w^i.val) * X i

def outerWeightedCharpoly {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) : Polynomial (Polynomial ℝ) :=
  let W := weightedVariablePolynomial (M := M) (4*((d-1 : ℕ):ℝ)+1)
  (reductionMatrix (d-1) (outerRelations H d) (outerRelations_degree H d hd)
    (map Polynomial.C W)).charpoly

theorem outerWeightedCharpoly_monic {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) : (outerWeightedCharpoly H d hd).Monic :=
  Matrix.charpoly_monic _

theorem outerWeightedCharpoly_natDegree {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) : (outerWeightedCharpoly H d hd).natDegree = (d-1)^M := by
  simp [outerWeightedCharpoly,Matrix.charpoly_natDegree_eq_dim]

theorem outerWeightedCharpoly_zero_roots {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1)
    (x : Fin M → ℂ) (hx : ∀ i, x i^(d-1) = 1) :
    Polynomial.aeval (weightedComplexSum (4*((d-1 : ℕ):ℝ)+1) x)
      ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom 0)) = 0 := by
  classical
  let f := (algebraMap ℝ ℂ).comp (Polynomial.evalRingHom 0)
  have hrel (i : Fin M) : x i^(d-1) = eval₂ f x (outerRelations H d i) := by
    have hzero : f (Polynomial.C (1/(d:ℝ)) * Polynomial.X) = 0 := by
      simp [f,Polynomial.evalRingHom,Polynomial.eval₂RingHom]
    simp only [outerRelations,eval₂_add,eval₂_one,eval₂_mul,eval₂_C,hzero,hx,zero_mul,add_zero]
  have he := reductionMatrix_eval_charpoly_zero (d-1) (by omega)
    (outerRelations H d) (outerRelations_degree H d hd) f x hrel
    (map Polynomial.C (weightedVariablePolynomial (M := M) (4*((d-1 : ℕ):ℝ)+1)))
  have hval : eval₂ f x
      (map Polynomial.C (weightedVariablePolynomial (M := M) (4*((d-1 : ℕ):ℝ)+1))) =
      weightedComplexSum (4*((d-1 : ℕ):ℝ)+1) x := by
    rw [eval₂_map]
    simp [weightedVariablePolynomial, weightedComplexSum, f, Polynomial.evalRingHom,
      Polynomial.eval₂RingHom, eval₂_eq_eval_map, map_sum, map_mul]
  rw [hval] at he
  change Polynomial.eval₂ _ _ _ = _
  rw [Polynomial.eval₂_map]
  exact he

theorem outerWeightedCharpoly_zero_separable {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) :
    ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom 0)).Separable := by
  classical
  let s := d-1
  have hs : s ≠ 0 := by dsimp [s]; omega
  let _ : NeZero s := ⟨hs⟩
  let _ : Fintype (rootsOfUnity s ℂ) := Fintype.ofFinite _
  let P := (outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom 0)
  have hm : P.Monic := (outerWeightedCharpoly_monic H d hd).map _
  have hn : P.natDegree = s^M := by
    rw [(outerWeightedCharpoly_monic H d hd).natDegree_map,outerWeightedCharpoly_natDegree]
  let f (x : Fin M → rootsOfUnity s ℂ) : P.rootSet ℂ :=
    ⟨weightedComplexSum (4*(s:ℝ)+1) (fun i => ((x i).val : ℂ)),
      Polynomial.mem_rootSet.mpr ⟨hm.ne_zero,outerWeightedCharpoly_zero_roots H d hd _
        (fun i => by
          exact congrArg (fun u : Units ℂ => (u:ℂ)) (((mem_rootsOfUnity s (x i).val).mp (x i).2)))⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    have hx (x : Fin M → rootsOfUnity s ℂ) (i : Fin M) : ((x i).val : ℂ)^s = 1 :=
      congrArg (fun u : Units ℂ => (u:ℂ)) (((mem_rootsOfUnity s (x i).val).mp (x i).2))
    have H := weightedRootUnitySum_injective hs _ _ (hx x) (hx y)
      (congrArg Subtype.val he)
    funext i
    exact Subtype.ext (Units.ext (congrFun H i))
  have hcard : Fintype.card (Fin M → rootsOfUnity s ℂ) = s^M := by
    rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
  apply (Polynomial.card_rootSet_eq_natDegree_iff_of_splits (K := ℂ) hm.ne_zero (IsAlgClosed.splits _)).mp
  apply le_antisymm
  · simp only [Polynomial.rootSet_def,Finset.coe_sort_coe,Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le))
  · rw [hn,← hcard]
    exact Fintype.card_le_of_injective f hf

end Vienna14
#print axioms Vienna14.outerWeightedCharpoly_zero_separable
