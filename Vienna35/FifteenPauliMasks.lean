module
public import Mathlib.Tactic

@[expose] public section
namespace Vienna35.Fifteen

abbrev PauliMask := Nat × Nat

def mulMask (u v : PauliMask) : PauliMask :=
  (u.1 ^^^ v.1, u.2 ^^^ v.2)

def suppMask (u : PauliMask) : Nat := u.1 ||| u.2

def popMask (n : Nat) : Nat :=
  ((List.range 15).filter (fun i => n.testBit i)).length

def commuteMask (u v : PauliMask) : Bool :=
  (popMask (u.1 &&& v.2) + popMask (u.2 &&& v.1)) % 2 == 0

def parseMask (s : String) : PauliMask :=
  ((s.toList.zipIdx.filter fun p => p.1 == 'X' || p.1 == 'Y').foldl (fun n p => n + 2^p.2) 0,
   (s.toList.zipIdx.filter fun p => p.1 == 'Z' || p.1 == 'Y').foldl (fun n p => n + 2^p.2) 0)

def rotMask (i x : Nat) : Nat := ((x <<< i) ||| (x >>> (15-i))) &&& 32767

def genMasks : List PauliMask :=
  ["XYXIXYIZZXIIIII", "ZXZIZXIYYZIIIII"].flatMap fun s =>
    let p := parseMask s
    (List.range 6).map fun i => (rotMask i p.1, rotMask i p.2)

def groupMasks : List PauliMask :=
  genMasks.foldl (fun l p => l ++ l.map (mulMask p)) [(0,0)]

def logicalMask : PauliMask := (1893,0)

def weightCount (i : Nat) : Nat :=
  (groupMasks.filter fun p => popMask (suppMask p) == i).length

def groupCodes : List Nat := groupMasks.map fun p => p.1 + 32768*p.2

def cosetLowSupport : List Nat :=
  ((groupMasks.map fun p => suppMask (mulMask logicalMask p)).filter
    fun u => popMask u ≤ 7).eraseDups

def sevenCutMasks : List Nat :=
  ((List.range 15).sublistsLen 7).map fun l => l.foldl (fun n i => n + 2^i) 0

def pauliBad (cut : Nat) : Bool :=
  cosetLowSupport.any fun support => support &&& cut == support

theorem genMasks_pairwise :
    (genMasks.all fun u => genMasks.all (commuteMask u)) = true := by decide +kernel

theorem logicalMask_commutes :
    genMasks.all (commuteMask logicalMask) = true := by decide +kernel



/-- Bit-indexed product; the concrete label table is computed from the
manuscript's two Pauli strings and its specified shifts. -/
def wordAt (k : Nat) : PauliMask :=
  genMasks.zipIdx.foldl (fun acc pi => if k.testBit pi.2 then mulMask acc pi.1 else acc) (0,0)

def chunkCodes (j : Nat) : List Nat :=
  (List.range 64).map fun i => let p := wordAt (j*64+i); p.1 + 32768*p.2

def chunkWeights (j : Nat) : List Nat :=
  (List.range 64).map fun i => popMask (suppMask (wordAt (j*64+i)))

def chunkSmallSupports (j : Nat) : List Nat :=
  ((List.range 64).map fun i => suppMask (mulMask logicalMask (wordAt (j*64+i)))).filter
    fun s => popMask s ≤ 7

theorem genMasks_value :
    genMasks = [(567,418),(1134,836),(2268,1672),(4536,3344),(9072,6688),(18144,13376),
      (418,917),(836,1834),(1672,3668),(3344,7336),(6688,14672),(13376,29344)] := by
  decide +kernel

#print axioms Vienna35.Fifteen.genMasks_pairwise
#print axioms Vienna35.Fifteen.logicalMask_commutes

end Vienna35.Fifteen
