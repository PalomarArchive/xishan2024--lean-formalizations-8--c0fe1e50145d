module
public import Vienna35.ElevenData
public import Vienna35.ElevenElimination
public import Mathlib.Data.List.Sublists

@[expose] public section
namespace Vienna35.Eleven
open Matrix

def cutLists : List (List (Fin 11)) := (List.finRange 11).sublistsLen 5

def retained (A : List (Fin 11)) (i : Fin 5) : Fin 11 := A[i.val]?.getD 0

def traced (A : List (Fin 11)) (j : Fin 6) : Fin 11 :=
  ((List.finRange 11).filter (fun b => ! A.contains b))[j.val]?.getD 0

def ma (A : List (Fin 11)) : Matrix (Fin 5) (Fin 6) F3 :=
  Matrix.of (fun i j => ternaryM (retained A i) j)

def mb (A : List (Fin 11)) : Matrix (Fin 6) (Fin 6) F3 :=
  Matrix.of (fun i j => ternaryM (traced A i) j)

def graphBlock (A : List (Fin 11)) : Matrix (Fin 5) (Fin 6) F4 :=
  Matrix.of (fun i j => quaternaryG (retained A i) (traced A j))

def augFin (M : Matrix (Fin 6) (Fin 6) F3) (p : Fin 6) : Matrix (Fin 7) (Fin 6) F3 :=
  Matrix.of (fun i j => Fin.lastCases (if j=p then 1 else 0) (fun r => M r j) i)

def labelFlag (f : Fin 6 → F3) (h : Fin 6 → F3)
    (L : Fin 6 → F4) (w : Fin 6 → F4) : Bool :=
  decide (dotProduct f h ≠ 0) && decide (dotProduct L w ≠ 0)

def checkBranches (A : List (Fin 11)) : Bool :=
  let M := mb A
  if checkLeft (proposeLeft M) M then true else
    match proposeNull M, proposeNull (graphBlock A) with
    | some (p,h), some (_,w) =>
      let aug := augFin M p
      decide (h p = 1) && checkNull M h && checkLeft (proposeLeft aug) aug &&
      checkNull (graphBlock A) w &&
      xor (labelFlag ell h (u ∘ traced A) w) (labelFlag m₀ h (v ∘ traced A) w)
    | _, _ => false

def checkCut (A : List (Fin 11)) : Bool :=
  checkRight (proposeRight (ma A)) (ma A) &&
  checkRight (proposeRight (graphBlock A)) (graphBlock A) &&
  checkBranches A

theorem checkCut_sound {A : List (Fin 11)} (h : checkCut A = true) :
    Function.Surjective (ma A).mulVec ∧ Function.Injective (graphBlock A)ᵀ.mulVec := by
  simp only [checkCut, Bool.and_eq_true] at h
  constructor
  · exact surjective_of_right_inverse (checkRight_sound h.1.1)
  · apply injective_of_left_inverse (L := (proposeRight (graphBlock A))ᵀ)
    rw [← Matrix.transpose_mul, checkRight_sound h.1.2, Matrix.transpose_one]

end Vienna35.Eleven
