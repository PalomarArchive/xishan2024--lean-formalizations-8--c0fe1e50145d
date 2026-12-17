module
public import Vienna35.ElevenPackedChecks
public import Vienna35.ThirteenLabelSchedule

@[expose] public section
namespace Vienna35.Thirteen
open Matrix

def cutLists : List (List (Fin 13)) := (List.finRange 13).sublistsLen 6

def retained (A : List (Fin 13)) (i : Fin 6) : Fin 13 := A[i.val]?.getD 0

def traced (A : List (Fin 13)) (j : Fin 7) : Fin 13 :=
  ((List.finRange 13).filter fun i => ! A.contains i)[j.val]?.getD 0

def ringOffset (i j : Fin 13) : Fin 13 :=
  ⟨(j.val + 13 - i.val) % 13, Nat.mod_lt _ (by decide)⟩

def binaryRow : Fin 13 → ZMod 2 := ![0,0,1,1,0,0,0,0,0,0,1,1,0]

def ternaryRow : Fin 13 → ZMod 3 := ![0,0,0,0,1,2,2,2,2,1,0,0,0]

/-- Inverse of the manuscript's old-position to new-position permutation. -/
def ternaryOld : Fin 13 → Fin 13 := ![10,7,6,4,11,5,1,8,2,0,12,9,3]

def binaryGraph (i j : Fin 13) : ZMod 2 := binaryRow (ringOffset i j)

def ternaryGraph (i j : Fin 13) : ZMod 3 :=
  ternaryRow (ringOffset (ternaryOld i) (ternaryOld j))

def binaryLabels : Fin 4 → Fin 13 → ZMod 2 :=
  ![![1,0,0,0,1,0,1,0,0,0,1,0,0],
    ![0,1,0,0,0,1,0,1,0,0,0,1,0],
    ![1,1,0,1,0,1,1,0,1,1,0,1,1],
    ![0,1,1,1,0,1,0,0,0,1,0,0,0]]

def ternaryLabelsOld : Fin 2 → Fin 13 → ZMod 3 :=
  ![![1,1,1,1,2,0,1,2,0,1,2,0,1],
    ![0,1,2,0,0,0,0,0,2,0,1,2,1]]

def ternaryLabels (r : Fin 2) (i : Fin 13) : ZMod 3 := ternaryLabelsOld r (ternaryOld i)

def binaryPairGraph (i j : Fin 13 × Fin 2) : ZMod 2 :=
  let h := (ringOffset i.1 j.1).val
  if h = 0 then 0 else
  if h ≤ 6 then (if Nat.testBit 1488697 (4*(h-1)+2*i.2.val+j.2.val) then 1 else 0)
  else (if Nat.testBit 1488697 (4*(12-h)+2*j.2.val+i.2.val) then 1 else 0)

def binaryPairLabelMasks : Fin 2 → Nat :=
  ![0b10001010000101001100010010, 0b1001001010111001001000011]

def binaryPairLabels (r : Fin 2) (i : Fin 13 × Fin 2) : ZMod 2 :=
  if Nat.testBit (binaryPairLabelMasks r) (2*i.1.val+i.2.val) then 1 else 0

def singleCut {F : Type*} (A : List (Fin 13)) (G : Fin 13 → Fin 13 → F) :
    Matrix (Fin 7) (Fin 6) F := Matrix.of fun i j => G (traced A i) (retained A j)

def singleLabels {F : Type*} {r : Nat} (A : List (Fin 13)) (L : Fin r → Fin 13 → F) :
    Matrix (Fin r) (Fin 6) F := Matrix.of fun i j => L i (retained A j)

def pairCut (A : List (Fin 13)) : Matrix (Fin 14) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j =>
    binaryPairGraph
      (traced A ⟨i.val/2,by omega⟩,⟨i.val%2,by omega⟩)
      (retained A ⟨j.val/2,by omega⟩,⟨j.val%2,by omega⟩)

def pairLabels (A : List (Fin 13)) : Matrix (Fin 2) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j => binaryPairLabels i (retained A ⟨j.val/2,by omega⟩,⟨j.val%2,by omega⟩)

/-- Check normalized response digits rather than only the fact that
some coordinate has nonzero response. -/
def augmented {m n : Nat} {F : Type*} [Zero F] [One F]
    (M : Matrix (Fin m) (Fin n) F) (p : Fin n) : Matrix (Fin (m+1)) (Fin n) F :=
  Matrix.of fun i j => Fin.lastCases (if j = p then 1 else 0) (fun k => M k j) i

structure CutWitness where
  left : Nat
  pivot : Nat
  null : Nat
  response : Nat
  scale : Nat
  deriving Inhabited

def check {q m n s : Nat} [Fact q.Prime]
    (M : Matrix (Fin m) (Fin n) (ZMod q)) (L : Matrix (Fin s) (Fin n) (ZMod q))
    (w : CutWitness) : Bool :=
  if hp : w.pivot < n then
    let p : Fin n := ⟨w.pivot,hp⟩
    let v := digits q n w.null
    let f := L *ᵥ v
    decide (v p = 1) && Eleven.checkNull M v &&
    Eleven.checkLeft (Eleven.packedMat q (fun i => (i : ZMod q)) w.left) (augmented M p) &&
    ((List.finRange s).any fun j => decide (f j ≠ 0)) &&
    decide ((w.scale : ZMod q) ≠ 0) &&
    ((List.finRange s).all fun j => decide (f j = (w.scale : ZMod q) * digits q s w.response j))
  else
    decide (w.response = 0) &&
    Eleven.checkLeft (Eleven.packedMat q (fun i => (i : ZMod q)) w.left) M

end Vienna35.Thirteen
