module
public import Vienna35.ThirteenCutIndex
public import Vienna35.GraphProductCut
public import Vienna35.FiniteFieldPhase
public import Vienna35.RepeatedBranchCompression

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical
open Matrix

def primePhase (q : ℕ) [Fact q.Prime] : FieldPhase (ZMod q) :=
  let ψ : AddChar (ZMod q) ℂ := ZMod.stdAddChar
  { χ := ψ
    zero := ψ.map_zero_eq_one
    add := ψ.map_add_eq_mul
    star_neg := fun a => by
      simp only [ψ,ZMod.stdAddChar_apply]
      rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
      rfl
    sum_zero := AddChar.sum_eq_zero_iff_ne_zero.mpr (by
      intro h
      apply (one_ne_zero : (1 : ZMod q) ≠ 0)
      apply ZMod.injective_stdAddChar
      rw [show (ZMod.stdAddChar : AddChar (ZMod q) ℂ) = ψ from rfl,h]
      simp) }

theorem binaryGraph_symmetric : ∀ i j, binaryGraph i j = binaryGraph j i := by
  decide +kernel

theorem ternaryGraph_symmetric : ∀ i j, ternaryGraph i j = ternaryGraph j i := by
  decide +kernel

theorem binaryPairGraph_symmetric : ∀ i j, binaryPairGraph i j = binaryPairGraph j i := by
  decide +kernel

def physicalCut (S : Finset (Fin 13)) (h : S.card = 6) : Fin 6 ⊕ Fin 7 ≃ Fin 13 :=
  (Equiv.sumCongr (indexCut S h) ((indexCut Sᶜ (by simp [Finset.card_compl,h])).trans
    (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))).trans
    (Equiv.sumCompl (p := fun i => i ∈ S))

theorem physicalCut_inl (S : Finset (Fin 13)) (h : S.card = 6) (i : Fin 6) :
    physicalCut S h (.inl i) = retained (cutList S) i :=
  indexCut_retained S h i

theorem physicalCut_inr (S : Finset (Fin 13)) (h : S.card = 6) (i : Fin 7) :
    physicalCut S h (.inr i) = traced (cutList S) i :=
  indexCut_traced S h i

abbrev splitPair {n : ℕ} : Fin (2*n) ≃ Fin n × Fin 2 :=
  (finCongr (Nat.mul_comm 2 n)).trans finProdFinEquiv.symm

theorem splitPair_fst {n : ℕ} (i : Fin (2*n)) : (splitPair i).1.val = i.val / 2 := rfl
theorem splitPair_snd {n : ℕ} (i : Fin (2*n)) : (splitPair i).2.val = i.val % 2 := rfl

def pairPhysicalCut (S : Finset (Fin 13)) (h : S.card = 6) : Fin 12 ⊕ Fin 14 ≃ Fin 26 :=
  ((Equiv.sumCongr splitPair splitPair).trans (Equiv.sumProdDistrib (Fin 6) (Fin 7) (Fin 2)).symm).trans
    ((Equiv.prodCongr (physicalCut S h) (Equiv.refl _)).trans (splitPair (n := 13)).symm)

theorem pairPhysicalCut_inl (S : Finset (Fin 13)) (h : S.card = 6) (i : Fin 12) :
    splitPair (pairPhysicalCut S h (.inl i)) =
      (retained (cutList S) (splitPair (n := 6) i).1,(splitPair (n := 6) i).2) := by
  change splitPair ((splitPair (n := 13)).symm (physicalCut S h (.inl (splitPair (n := 6) i).1),(splitPair (n := 6) i).2)) = _
  rw [Equiv.apply_symm_apply,physicalCut_inl]

theorem pairPhysicalCut_inr (S : Finset (Fin 13)) (h : S.card = 6) (i : Fin 14) :
    splitPair (pairPhysicalCut S h (.inr i)) =
      (traced (cutList S) (splitPair (n := 7) i).1,(splitPair (n := 7) i).2) := by
  change splitPair ((splitPair (n := 13)).symm (physicalCut S h (.inr (splitPair (n := 7) i).1),(splitPair (n := 7) i).2)) = _
  rw [Equiv.apply_symm_apply,physicalCut_inr]

def graphLabel {F I : Type} [Field F] {r : ℕ} (L : Fin r → I → F) (a : Fin r → F) (i : I) : F :=
  ∑ j, L j i * a j

theorem graphLabel_eq_mulVec {F I : Type} [Field F] {r : ℕ} (L : Fin r → I → F) (a : Fin r → F) :
    graphLabel L a = (Matrix.of L)ᵀ *ᵥ a := rfl

def pairGraphFlat (i j : Fin 26) : ZMod 2 := binaryPairGraph (splitPair i) (splitPair j)
def pairLabelsFlat (r : Fin 2) (i : Fin 26) : ZMod 2 := binaryPairLabels r (splitPair i)

def graphNormal (q n : ℕ) : ℂ := (((Real.sqrt q)^n : ℝ) : ℂ)⁻¹

theorem graphNormal_cut_value (q n m k : ℕ) (hq : q ≠ 0) (hn : n = m+k) :
    graphNormal q n * star (graphNormal q n) * (↑(q^k : ℕ) : ℂ) = (↑(q^m : ℕ) : ℂ)⁻¹ := by
  have hx : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  have hs : Real.sqrt (q:ℝ) ^ 2 = q := Real.sq_sqrt hx
  have hprod : (Real.sqrt (q:ℝ) ^ n) * (Real.sqrt (q:ℝ) ^ n) = (q:ℝ)^n := by
    rw [← mul_pow,← sq,hs]
  rw [graphNormal,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,
    ← Complex.ofReal_mul,hprod,hn,pow_add,Complex.ofReal_mul,Nat.cast_pow,Nat.cast_pow]
  push_cast
  have hq'' : ((q:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq'
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  field_simp

#print axioms pairPhysicalCut_inl
#print axioms graphNormal_cut_value
end
end Vienna35.Thirteen
