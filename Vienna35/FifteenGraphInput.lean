module
public import Vienna35.ElevenPackedChecks

@[expose] public section
namespace Vienna35.Fifteen

structure GraphInput where
  fieldSize : Nat
  graph : List Nat
  labels : List (List Nat)
  deriving Inhabited

/-- Original fifteen-party circulant graphs, in the paper's residue coding. -/
def graph4 : GraphInput :=
  ⟨4,[0,1,2,1,1,0,0,0,0,0,0,1,1,2,1],
    [[3,3,3,3,3,2,3,1,2,0,3,3,0,3,3],[0,1,2,3,2,1,1,0,0,1,1,1,1,0,0]]⟩

def graph3 : GraphInput :=
  ⟨3,[0,1,0,0,2,0,2,1,1,2,0,2,0,0,1],
    [[1,2,0,1,1,2,2,0,0,0,1,1,0,1,2],[0,0,0,0,2,1,0,1,1,0,2,2,2,1,0],
     [2,1,0,1,2,1,0,2,0,1,2,1,2,0,2]]⟩

def graph5 : GraphInput :=
  ⟨5,[0,0,1,0,3,2,2,1,1,2,2,3,0,1,0],[(List.replicate 15 1)]⟩

def graph7 : GraphInput := ⟨7,[0,0,0,0,1,2,1,5,5,1,2,1,0,0,0],[]⟩

def graph8 : GraphInput := ⟨8,[0,0,0,1,2,0,2,7,7,2,0,2,1,0,0],[]⟩

def graph3binary : GraphInput :=
  ⟨3,[0,1,2,2,1,0,1,0,0,1,0,1,2,2,1],
    [[2,0,0,2,0,2,1,2,0,2,1,1,2,2,0],[0,0,0,0,2,0,1,2,2,0,2,0,0,1,2],
     [0,0,1,0,0,2,2,2,0,2,2,0,0,2,1]]⟩

def graph5binary : GraphInput :=
  ⟨5,[0,0,1,4,1,1,2,0,0,2,1,1,4,1,0],[(List.replicate 15 1)]⟩

def graphWellFormed (p : GraphInput) : Bool :=
  (p.graph.length == 15) &&
  (p.graph[0]?.getD p.fieldSize == 0) &&
  (List.range 15).all (fun i => p.graph[i]?.getD 0 == p.graph[(15-i)%15]?.getD 0) &&
  (p.graph.all fun i => i < p.fieldSize) &&
  (p.labels.all fun s => s.length == 15 && s.all (· < p.fieldSize))

theorem graphInputs_wellFormed :
    [graph4, graph3, graph5, graph7, graph8, graph3binary, graph5binary].all graphWellFormed =
      true := by decide +kernel

def cutLists : List (List (Fin 15)) := (List.finRange 15).sublistsLen 7

def kept (A : List (Fin 15)) (j : Fin 7) : Fin 15 := A[j.val]?.getD 0

def traced (A : List (Fin 15)) (i : Fin 8) : Fin 15 :=
  ((List.finRange 15).filter fun j => !A.contains j)[i.val]?.getD 0

def graphCoeff (g : GraphInput) (i j : Fin 15) : Nat :=
  g.graph[(j.val + 15 - i.val) % 15]?.getD 0

def graphCut {F : Type*} (g : GraphInput) (decode : Nat → F) (A : List (Fin 15)) :
    Matrix (Fin 8) (Fin 7) F :=
  Matrix.of fun i j => decode (graphCoeff g (traced A i) (kept A j))

def labelCut {F : Type*} (g : GraphInput) (decode : Nat → F) (A : List (Fin 15)) :
    Matrix (Fin g.labels.length) (Fin 7) F :=
  Matrix.of fun i j => decode ((g.labels[i.val]?.getD [])[((kept A j).val)]?.getD 0)

#print axioms Vienna35.Fifteen.graphInputs_wellFormed
end Vienna35.Fifteen
