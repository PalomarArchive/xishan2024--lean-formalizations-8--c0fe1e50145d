module
public import Vienna35.FifteenConcretePauli

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open Matrix
open scoped Matrix

def maskWords : List PauliMask → List PauliMask
  | [] => [(0,0)]
  | p::G => let w := maskWords G; w ++ w.map (mulMask p)

theorem mulMask_assoc (p q r : PauliMask) :
    mulMask (mulMask p q) r = mulMask p (mulMask q r) := by
  simp [mulMask,Nat.xor_assoc]

theorem maskWords_append (G H : List PauliMask) :
    maskWords (G++H) = (maskWords G).flatMap (fun p => (maskWords H).map (mulMask p)) := by
  induction G with
  | nil =>
    have hi : mulMask (0,0) = id := by funext ⟨a,b⟩; simp [mulMask]
    simp [maskWords,hi]
  | cons p G ih =>
    simp only [List.cons_append,maskWords,ih,List.flatMap_append,List.flatMap_map]
    congr 1
    rw [List.map_flatMap]
    congr 1
    funext q
    simp [List.map_map,Function.comp_def,mulMask_assoc]

theorem maskVec_xor (a b : Nat) : maskVec (a ^^^ b) = maskVec a + maskVec b := by
  funext i
  simp only [maskVec,Nat.testBit_xor,Pi.add_apply]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

def LabelRep (p : PauliMask) (M : Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ) : Prop :=
  ∃ z : ℂ, M = z • pauliOp (maskVec p.1) (maskVec p.2)

theorem LabelRep_mul {p q : PauliMask}
    {M N : Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ}
    (hM : LabelRep p M) (hN : LabelRep q N) : LabelRep (mulMask p q) (M*N) := by
  obtain ⟨z,rfl⟩ := hM
  obtain ⟨w,rfl⟩ := hN
  refine ⟨z*w*pauliSign (maskVec q.2 ⬝ᵥ maskVec p.1),?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pauliOp_mul,smul_smul]
  simp only [mulMask,maskVec_xor]

theorem labelRep_one : LabelRep (0,0) 1 := by
  refine ⟨1,?_⟩
  have h : maskVec 0 = 0 := by funext i; simp [maskVec]
  simp [h,pauliOp_zero]

theorem labelRep_gen (p : PauliMask) : LabelRep p (manuscriptGenPauli p) := by
  refine ⟨-(if maskVec p.2 ⬝ᵥ maskVec p.1 = 0 then 1 else Complex.I),?_⟩
  simp [manuscriptGenPauli,maskPauli,pauliInvolution]

theorem stabilizerWords_labelRep (G : List PauliMask) :
    List.Forall₂ LabelRep (maskWords G) (stabilizerWords (G.map manuscriptGenPauli)) := by
  induction G with
  | nil => exact List.Forall₂.cons labelRep_one List.Forall₂.nil
  | cons p G h =>
    simp only [List.map_cons,stabilizerWords,maskWords]
    apply List.rel_append h
    exact (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.Forall₂.imp (fun _ _ hp => LabelRep_mul (labelRep_gen p) hp) h)))

#print axioms Vienna35.Fifteen.stabilizerWords_labelRep
end
end Vienna35.Fifteen
