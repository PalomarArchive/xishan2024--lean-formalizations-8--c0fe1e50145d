module
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

@[instance_reducible] def replicaAction (n : ℕ) (X : Type*) : MulAction (Equiv.Perm (Fin n)) (Fin n → X) where
  smul p x := x ∘ ⇑(p⁻¹)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] replicaAction

variable {X : Type*} [LinearOrder X] {n : ℕ}

def replicaVector (x : Fin n → X) : List.Vector X n :=
  ⟨List.ofFn x, List.length_ofFn⟩

theorem exists_replica_perm_of_list_perm {x y : Fin n → X}
    (h : (List.ofFn x).Perm (List.ofFn y)) : ∃ p : Equiv.Perm (Fin n), p • y = x := by
  let sx := Tuple.sort x
  let sy := Tuple.sort y
  have hsort : x ∘ sx = y ∘ sy := List.ofFn_injective <|
    ((sx.ofFn_comp_perm x).trans (h.trans (sy.ofFn_comp_perm y).symm)).eq_of_pairwise'
      (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort y).sortedLE_ofFn.pairwise
  refine ⟨sx * sy⁻¹, ?_⟩
  funext i
  have h' := congrFun hsort (sx⁻¹ i)
  change y (((sx * sy⁻¹)⁻¹ : Equiv.Perm (Fin n)) i) = x i
  rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
  simpa [Function.comp_def] using h'.symm

def replicaOrbit_to_sym' :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → X)) → Sym.Sym' X n :=
  Quotient.lift (fun x => Quotient.mk (List.Vector.Perm.isSetoid X n) (replicaVector x)) (by
    intro x y h
    obtain ⟨p, hp⟩ := MulAction.orbitRel_apply.mp h
    apply Quotient.sound
    change (List.ofFn x).Perm (List.ofFn y)
    rw [← hp]
    exact (p⁻¹).ofFn_comp_perm y)

theorem replicaOrbit_to_sym'_bijective :
    Function.Bijective (replicaOrbit_to_sym' (X := X) (n := n)) := by
  constructor
  · intro a b
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    intro he
    have hp : (List.ofFn x).Perm (List.ofFn y) :=
      Quotient.exact (s := List.Vector.Perm.isSetoid X n) he
    apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr (exists_replica_perm_of_list_perm hp)
  · intro a
    obtain ⟨⟨l, hl⟩, rfl⟩ := Quotient.exists_rep a
    subst n
    refine ⟨Quotient.mk _ l.get, ?_⟩
    change Quotient.mk _ (replicaVector l.get) = _
    congr 1
    exact Subtype.ext (List.ofFn_get l)

def replicaOrbitEquivSym :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → X)) ≃ Sym X n :=
  (Equiv.ofBijective replicaOrbit_to_sym' replicaOrbit_to_sym'_bijective).trans
    Sym.symEquivSym'.symm

#print axioms Vienna35.replicaOrbitEquivSym
end
end Vienna35
