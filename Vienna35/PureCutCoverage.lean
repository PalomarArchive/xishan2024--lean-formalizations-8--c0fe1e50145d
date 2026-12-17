module
public import Vienna35.PureCutCertificate
public import Vienna35.PureGraphAME
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace Vienna35.PureCuts
open Matrix
open scoped BigOperators Classical

def halfBatch (n k b w : ℕ) [NeZero n] : List (List (Fin n)) :=
  ((halfCuts n k).drop (w*b)).take w

theorem halfCoverage {n k w count : ℕ} [NeZero n] (hw : 0 < w)
    (hc : (halfCuts n k).length ≤ w*count) {G : List (Fin n) × ℕ → Bool}
    (data : Fin count → List ℕ)
    (hlen : ∀ b : Fin count, (halfBatch n k b w).length ≤ (data b).length)
    (hcheck : ∀ b : Fin count, ((halfBatch n k b w).zip (data b)).all G = true)
    {A : List (Fin n)} (hA : A ∈ halfCuts n k) : ∃ r, G (A,r) = true := by
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hA
  have hi : j < count*w := by rw [Nat.mul_comm]; exact hj.trans_le hc
  let b : Fin count := ⟨j/w, (Nat.div_lt_iff_lt_mul hw).2 hi⟩
  have hidx : w*b.val+j%w = j := by
    change w*(j/w)+j%w=j
    exact Nat.div_add_mod j w
  have hdr : j%w < ((halfCuts n k).drop (w*b.val)).length := by
    rw [List.length_drop]
    change j%w < (halfCuts n k).length - w*(j/w)
    change w*(j/w)+j%w = j at hidx
    omega
  have hlt : j%w < (halfBatch n k b w).length := by
    rw [halfBatch,List.length_take]
    exact Nat.lt_min.mpr ⟨Nat.mod_lt j hw,hdr⟩
  have hh : (halfBatch n k b w)[j%w] = A := by
    rw [← he]
    simp only [halfBatch,List.getElem_take,List.getElem_drop,hidx]
  have hmem : A ∈ halfBatch n k b w := hh ▸ List.getElem_mem hlt
  rw [← List.map_fst_zip (hlen b)] at hmem
  obtain ⟨⟨a,r⟩,hp,heq⟩ := List.mem_map.mp hmem
  change a = A at heq
  subst a
  exact ⟨r,List.all_eq_true.mp (hcheck b) _ hp⟩

def idxOther {n k : ℕ} (S : Finset (Fin n)) (h : Sᶜ.card = k) :
    Fin k ≃ {i : Fin n // i ∉ S} :=
  (idxCut Sᶜ h).trans (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))

def squareCut {n k : ℕ} (F : Type) (G : Fin n → Fin n → F)
    (S : Finset (Fin n)) (h : S.card = k) (h' : Sᶜ.card = k) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j => G (idxCut Sᶜ h' i).val (idxCut S h j).val

theorem cutWord_squareCut {n k : ℕ} [NeZero n] (F : Type)
    (G : Fin n → Fin n → F) (S : Finset (Fin n))
    (h : S.card = k) (h' : Sᶜ.card = k) (i j : Fin k) :
    squareCut F G S h h' i j =
      G (codeIndex (complementWord (cutWord S)) i) (codeIndex (cutWord S) j) := by
  simp only [squareCut,Matrix.of_apply,complementWord_cutWord,idxCut_val]

theorem cutZero_inverse {F : Type} [Field F] (E : FieldEncoding F)
    {n k q : ℕ} [NeZero n] (G : Fin n → Fin n → ℕ)
    (hall : ∀ A ∈ halfCuts n k, ∃ r, check q k E.add E.mul G A r = true)
    (S : Finset (Fin n)) (h : S.card = k) (h' : Sᶜ.card = k)
    (h0 : 0 ∈ S) :
    ∃ L : Matrix (Fin k) (Fin k) F,
      L * squareCut F (fun i j => E.decode (G i j)) S h h' = 1 := by
  obtain ⟨r,hr⟩ := hall (cutWord S) (cutWord_mem_halfCuts h h0)
  refine ⟨Matrix.of fun i j => E.decode (digitsAt q r (i*k+j)),?_⟩
  have hmat := check_sound E q k G (cutWord S) r hr
  convert hmat using 2
  ext i j
  exact cutWord_squareCut F _ S h h' i j

theorem all_square_cut_inverse {F : Type} [Field F] (E : FieldEncoding F)
    {n k q : ℕ} [NeZero n] (hn : n = 2*k)
    (G : Fin n → Fin n → ℕ) (hs : ∀ i j, G i j = G j i)
    (hall : ∀ A ∈ halfCuts n k, ∃ r, check q k E.add E.mul G A r = true)
    (S : Finset (Fin n)) (h : S.card = k) :
    ∃ L : Matrix (Fin k) (Fin k) F,
      L * squareCut F (fun i j => E.decode (G i j)) S h
        (by simp [Finset.card_compl,hn,h]; omega) = 1 := by
  have h' : Sᶜ.card = k := by simp [Finset.card_compl,hn,h]; omega
  by_cases h0 : 0 ∈ S
  · exact cutZero_inverse E G hall S h h' h0
  · have h0' : 0 ∈ Sᶜ := Finset.mem_compl.mpr h0
    have h'' : Sᶜᶜ.card = k := by simpa
    obtain ⟨L,hL⟩ := cutZero_inverse E G hall Sᶜ h' h'' h0'
    have ht := congrArg Matrix.transpose hL
    rw [Matrix.transpose_mul,Matrix.transpose_one] at ht
    have hm : (squareCut F (fun i j => E.decode (G i j)) Sᶜ h' h'').transpose =
        squareCut F (fun i j => E.decode (G i j)) S h h' := by
      ext i j
      simp only [Matrix.transpose_apply,cutWord_squareCut,complementWord_cutWord,compl_compl]
      rw [hs]
    rw [hm] at ht
    exact ⟨L.transpose,mul_eq_one_comm.mp ht⟩

theorem ame_of_all_inverse_certificates {F : Type} [Field F] [Fintype F]
    (E : FieldEncoding F) {n k q : ℕ} [NeZero n] (hn : n = 2*k)
    (hq : 0 < q) (a : Fin q ≃ F) (P : FieldPhase F)
    (G : Fin n → Fin n → ℕ) (hs : ∀ i j, G i j = G j i)
    (hall : ∀ A ∈ halfCuts n k, ∃ r, check q k E.add E.mul G A r = true) :
    ∃ v : Config n q → ℂ, AME v := by
  apply ame_of_pureGraph hq a P (fun i j => E.decode (G i j)) (fun i j => congrArg E.decode (hs i j))
  intro S hh x y hxy
  have h : S.card = k := by omega
  have h' : Sᶜ.card = k := by simp [Finset.card_compl,hn,h]; omega
  obtain ⟨L,hL⟩ := all_square_cut_inverse (q := q) E hn G hs hall S h
  let M := squareCut F (fun i j => E.decode (G i j)) S h h'
  let f := idxCut S h
  let g := idxOther S h'
  have hxy' : M *ᵥ (x ∘ f) = M *ᵥ (y ∘ f) := by
    funext i
    have he := congrFun hxy (g i)
    simp only [Matrix.mulVec, dotProduct, graphCutMatrix, Matrix.of_apply, Function.comp_apply] at he
    simpa only [M,squareCut,Matrix.mulVec,dotProduct,Matrix.of_apply,Function.comp_apply,
      ← Equiv.sum_comp f, g,idxOther,Equiv.trans_apply,Equiv.subtypeEquivRight_apply] using he
  have hv := congrArg (fun u => L *ᵥ u) hxy'
  simp only [Matrix.mulVec_mulVec,show L*M=1 from hL,Matrix.one_mulVec] at hv
  funext i
  have hi := congrFun hv (f.symm i)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi

#print axioms ame_of_all_inverse_certificates
end Vienna35.PureCuts
