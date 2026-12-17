module
public import Vienna35.FifteenBinaryGraphSeparation

@[expose] public section
namespace Vienna35.Fifteen
open Matrix

structure GraphCutCert where
  left : Nat
  anchor : Nat
  direction : Nat
  deriving Inhabited

def augmentCut {F : Type*} [Zero F] [One F] (M : Matrix (Fin 8) (Fin 7) F) (p : Fin 7) :
    Matrix (Fin 9) (Fin 7) F :=
  Matrix.of fun i j => Fin.lastCases (if j = p then 1 else 0) (fun k => M k j) i

def checkGraphRank {F : Type*} [Field F] [DecidableEq F] (g : GraphInput) (decode : Nat → F)
    (m : Nat) (c : GraphCutCert) : Bool :=
  let A := maskCut m
  let M := graphCut g decode A
  if h : c.anchor < 7 then
    let p : Fin 7 := ⟨c.anchor,h⟩
    let w : Fin 7 → F := Eleven.packedVec g.fieldSize decode c.direction
    decide (w p = 1) &&
    Eleven.checkNull M w &&
    Eleven.checkLeft (Eleven.packedMat g.fieldSize decode c.left) (augmentCut M p) &&
    ((List.finRange g.labels.length).any
      fun j => decide ((labelCut g decode A *ᵥ w) j ≠ 0))
  else
    Eleven.checkLeft (Eleven.packedMat g.fieldSize decode c.left) M

theorem kernel_line_of_augmented {F : Type*} [Field F]
    {M : Matrix (Fin 8) (Fin 7) F} {p : Fin 7} {w x : Fin 7 → F}
    {R : Matrix (Fin 7) (Fin 9) F} (hr : R * augmentCut M p = 1)
    (hw : M *ᵥ w = 0) (hp : w p = 1) (hx : M *ᵥ x = 0) :
    x = x p • w := by
  apply Eleven.injective_of_left_inverse hr
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Matrix.mulVec,dotProduct,augmentCut,Matrix.of_apply,Fin.lastCases_last]
    simp_rw [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [hp]
  · have hrow (z : Fin 7 → F) : (augmentCut M p *ᵥ z) j.castSucc = (M *ᵥ z) j := by
      simp [Matrix.mulVec,dotProduct,augmentCut]
    rw [hrow,hrow, Matrix.mulVec_smul, hx, hw]
    simp

theorem checkGraphRank_sound {F : Type*} [Field F] [DecidableEq F]
    {g : GraphInput} {decode : Nat → F} {m : Nat} {c : GraphCutCert}
    (h : checkGraphRank g decode m c = true) :
    let A := maskCut m
    let M := graphCut g decode A
    (7 ≤ c.anchor → Function.Injective M.mulVec) ∧
    (c.anchor < 7 → ∃ w : Fin 7 → F, M *ᵥ w = 0 ∧ labelCut g decode A *ᵥ w ≠ 0 ∧
      ∀ x : Fin 7 → F, M *ᵥ x = 0 → ∃ d : F, x = d • w) := by
  unfold checkGraphRank at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨by omega,fun _ => ?_⟩
    let p : Fin 7 := ⟨c.anchor,hp⟩
    let w : Fin 7 → F := Eleven.packedVec g.fieldSize decode c.direction
    have hn := Eleven.checkNull_sound h.1.1.2
    obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h.2
    refine ⟨w,hn,fun hz => (of_decide_eq_true hj) (congrFun hz j),?_⟩
    intro x hx
    exact ⟨x p,kernel_line_of_augmented (Eleven.checkLeft_sound h.1.2) hn h.1.1.1 hx⟩
  · exact ⟨fun _ => Eleven.injective_of_left_inverse (Eleven.checkLeft_sound h),by omega⟩

#print axioms Vienna35.Fifteen.checkGraphRank_sound
end Vienna35.Fifteen
