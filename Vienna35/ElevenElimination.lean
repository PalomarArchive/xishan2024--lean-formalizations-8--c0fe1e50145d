module
public import Vienna35.ElevenCertificates

@[expose] public section
namespace Vienna35.Eleven
open Matrix

section
variable {K : Type*} [Field K] [DecidableEq K]
local instance : Inhabited K := ⟨0⟩

def arrayMatrix {m n : Nat} (f : Matrix (Fin m) (Fin n) K) : Array (Array K) :=
  (List.finRange m).toArray.map fun i => (List.finRange n).toArray.map fun j => f i j

def pivotEliminate (R : Array (Array K)) (n : Nat) : Array (Array K) × Array Nat := Id.run do
  let mut a := R
  let mut p : Array Nat := #[]
  for j in [:n] do
    let i := p.size
    if let some l := (List.range' i (a.size-i)).find? (fun l => a[l]![j]! != 0) then
      let src := a[l]!
      let row := src.map (fun x => x * (src[j]!)⁻¹)
      a := (a.set! l a[i]!).set! i row
      for b in [:a.size] do
        if b ≠ i then
          let dst := a[b]!
          a := a.set! b ((dst.zip row).map (fun z => z.1 - dst[j]! * z.2))
      p := p.push j
  return (a,p)

def proposeLeft {m n : Nat} (M : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin n) (Fin m) K :=
  let r := (arrayMatrix M).mapIdx fun i row => row ++
    (List.range m).toArray.map (fun j => if i = j then 1 else 0)
  let A := (pivotEliminate r n).1
  fun i j => A[i.val]![n+j.val]!

def proposeRight {m n : Nat} (M : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin n) (Fin m) K :=
  (proposeLeft Mᵀ)ᵀ

def proposeNull {m n : Nat} (M : Matrix (Fin m) (Fin n) K) :
    Option (Fin n × (Fin n → K)) :=
  let (R,P) := pivotEliminate (arrayMatrix M) n
  match (List.finRange n).find? (fun (j : Fin n) => ! P.contains j.val) with
  | none => none
  | some free =>
    some (free, fun (j : Fin n) => if j = free then 1 else
      match P.toList.idxOf? j.val with
      | none => 0
      | some i => -R[i]![free.val]!)

/-- Kernel-check reduction uses only inverse and matrix-vector identities;
the elimination algorithm's output is not trusted. -/
def checkLeft {m n : Nat} (L : Matrix (Fin n) (Fin m) K) (M : Matrix (Fin m) (Fin n) K) :
    Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide ((L*M) i j = (1 : Matrix (Fin n) (Fin n) K) i j)

def checkRight {m n : Nat} (R : Matrix (Fin n) (Fin m) K) (M : Matrix (Fin m) (Fin n) K) :
    Bool :=
  (List.finRange m).all fun i => (List.finRange m).all fun j =>
    decide ((M*R) i j = (1 : Matrix (Fin m) (Fin m) K) i j)

def checkNull {m n : Nat} (M : Matrix (Fin m) (Fin n) K) (w : Fin n → K) : Bool :=
  (List.finRange m).all fun i => decide ((M *ᵥ w) i = 0)

theorem checkLeft_sound {m n : Nat} {M : Matrix (Fin m) (Fin n) K}
    {L : Matrix (Fin n) (Fin m) K} (h : checkLeft L M = true) :
    L*M = 1 := by
  funext i j
  simp [checkLeft, List.all_eq_true] at h
  exact h i j

theorem checkRight_sound {m n : Nat} {M : Matrix (Fin m) (Fin n) K}
    {R : Matrix (Fin n) (Fin m) K} (h : checkRight R M = true) :
    M*R = 1 := by
  funext i j
  simp [checkRight, List.all_eq_true] at h
  exact h i j

theorem checkNull_sound {m n : Nat} {M : Matrix (Fin m) (Fin n) K}
    {w : Fin n → K} (h : checkNull M w = true) :
    M *ᵥ w = 0 := by
  funext i
  simp [checkNull, List.all_eq_true] at h
  exact h i

end
end Vienna35.Eleven
