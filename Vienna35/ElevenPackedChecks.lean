module
public import Vienna35.ElevenRankChecks

@[expose] public section
namespace Vienna35.Eleven
open Matrix

/-- Only small base-three and base-four numerals are stored. Each denotes
an inverse witness or a null vector, not a claimed output rank. -/
structure PackedCut where
  rA : Nat
  rG : Nat
  lB : Nat
  pivot : Nat
  hB : Nat
  wG : Nat
  deriving Inhabited

def packedVec {K : Type*} {n : Nat} (q : Nat) (decode : Nat → K) (bits : Nat) :
    Fin n → K :=
  fun i => decode (bits / q ^ i.val % q)

def packedMat {K : Type*} {m n : Nat} (q : Nat) (decode : Nat → K) (bits : Nat) :
    Matrix (Fin m) (Fin n) K :=
  Matrix.of (fun i j => decode (bits / q ^ (i.val * n + j.val) % q))

def checkPackedBranches (A : List (Fin 11)) (P : PackedCut) : Bool :=
  if hp : P.pivot < 6 then
    let p : Fin 6 := ⟨P.pivot, hp⟩
    let h := packedVec 3 (fun k => (k : F3)) P.hB
    let w := packedVec 4 gf4decode P.wG
    decide (h p = 1) && checkNull (mb A) h &&
    checkLeft (packedMat 3 (fun k => (k : F3)) P.lB) (augFin (mb A) p) &&
    checkNull (graphBlock A) w &&
    xor (labelFlag ell h (u ∘ traced A) w) (labelFlag m₀ h (v ∘ traced A) w)
  else
    checkLeft (packedMat 3 (fun k => (k : F3)) P.lB) (mb A)

def checkPacked (A : List (Fin 11)) (P : PackedCut) : Bool :=
  checkRight (packedMat 3 (fun k => (k : F3)) P.rA) (ma A) &&
  checkRight (packedMat 4 gf4decode P.rG) (graphBlock A) &&
  checkPackedBranches A P

theorem checkPacked_sound {A : List (Fin 11)} {P : PackedCut} (h : checkPacked A P = true) :
    Function.Surjective (ma A).mulVec ∧ Function.Injective (graphBlock A)ᵀ.mulVec := by
  simp only [checkPacked, Bool.and_eq_true] at h
  constructor
  · exact surjective_of_right_inverse (checkRight_sound h.1.1)
  · apply injective_of_left_inverse (L := (packedMat 4 gf4decode P.rG)ᵀ)
    rw [← Matrix.transpose_mul, checkRight_sound h.1.2, Matrix.transpose_one]

end Vienna35.Eleven
