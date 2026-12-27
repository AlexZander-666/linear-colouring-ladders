import LadderBase

/-!
# Parent-edge interpretation of the ancestor model

The two representations give exactly the same height budgets. In the parent formulation
there is no ancestor relation among the input fields: the closure is computed from edges.
-/

namespace Ladder

open Relation

/-- An ordinary rooted forest. The relation is oriented from a parent to a child.
A step increases the zero-based level by one, so there are no directed cycles.
Each positive-level vertex has a unique parent and level-zero vertices are roots. -/
structure ParentForest (D : Set V) (h : ℕ) where
  edge : V → V → Prop
  lev : V → ℕ
  inside : ∀ x y, edge x y → x ∈ D ∧ y ∈ D
  one : ∀ x y z, edge x z → edge y z → x = y
  step : ∀ x y, edge x y → lev x + 1 = lev y
  prev : ∀ y ∈ D, 0 < lev y → ∃ x, edge x y
  height : ∀ x ∈ D, lev x < h
  covers : ∀ x ∈ D, ∀ y ∈ D, Adj x y →
    ReflTransGen edge x y ∨ ReflTransGen edge y x

noncomputable def parentDepth (D : Set V) : ℕ :=
  sInf {h | Nonempty (ParentForest D h)}

variable {D : Set V} {h : ℕ}

def Forest.parent (f : Forest D h) (x y : V) : Prop :=
  x ∈ D ∧ y ∈ D ∧ f.anc x y ∧ f.lev x + 1 = f.lev y

theorem Forest.parentUnique (f : Forest D h) (x y z : V)
    (xz : f.parent x z) (yz : f.parent y z) : x = y := by
  have xx := xz.2.2.2
  have yy := yz.2.2.2
  by_contra ne
  rcases f.chain x xz.1 y yz.1 z xz.2.1 xz.2.2.1 yz.2.2.1 with xy|yx
  · have := f.strict x xz.1 y yz.1 xy ne
    omega
  · have := f.strict y yz.1 x xz.1 yx (Ne.symm ne)
    omega

theorem Forest.parentExists (f : Forest D h) (y : V) (hy : y ∈ D) (pos : 0 < f.lev y) :
    ∃ x, f.parent x y := by
  obtain ⟨x,hx,r,t⟩ := f.levels y hy (f.lev y-1) (by omega)
  exact ⟨x,hx,hy,r,by omega⟩

theorem Forest.closure (f : Forest D h) (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D) :
    f.anc x y ↔ ReflTransGen f.parent x y := by
  constructor
  · intro xy
    induction k : f.lev y using Nat.strong_induction_on generalizing y with
    | h k ih =>
      by_cases e : x = y
      · subst y; exact .refl
      have d := f.strict x hx y hy xy e
      obtain ⟨z,p⟩ := f.parentExists y hy (by omega)
      have dz := p.2.2.2
      have xz : f.anc x z := by
        rcases f.chain x hx z p.1 y hy xy p.2.2.1 with u|v
        · exact u
        by_cases eq : z = x
        · subst z; exact f.refl x hx
        · have := f.strict z p.1 x hx v eq; omega
      exact .tail (ih (f.lev z) (by omega) z p.1 xz rfl) p
  · intro r
    induction r with
    | refl => exact f.refl x hx
    | @tail z y _ p ih =>
      exact f.trans x hx z p.1 y hy (ih p.1) p.2.2.1

def Forest.toParent (f : Forest D h) : ParentForest D h where
  edge := f.parent
  lev := f.lev
  inside := fun _ _ e ↦ ⟨e.1,e.2.1⟩
  one := f.parentUnique
  step := fun _ _ e ↦ e.2.2.2
  prev := f.parentExists
  height := f.height
  covers := by
    intro x hx y hy e
    exact (f.edges x hx y hy e).imp (f.closure x hx y hy).mp (f.closure y hy x hx).mp

theorem ParentForest.order (f : ParentForest D h) {x y : V}
    (r : ReflTransGen f.edge x y) : x = y ∨ f.lev x < f.lev y := by
  induction r with
  | refl => exact .inl rfl
  | @tail z y _ p ih =>
    have s := f.step z y p
    rcases ih with e|lt
    · subst z; omega
    · omega

theorem ParentForest.comparable (f : ParentForest D h) {x y z : V}
    (xz : ReflTransGen f.edge x z) (yz : ReflTransGen f.edge y z) :
    ReflTransGen f.edge x y ∨ ReflTransGen f.edge y x := by
  induction xz generalizing y with
  | refl => exact .inr yz
  | @tail b c xb bc ih =>
    cases yz with
    | refl => exact .inl (.tail xb bc)
    | @tail b' _ yb bc' =>
      obtain rfl := f.one _ _ _ bc bc'
      exact ih yb

theorem ParentForest.allLevels (f : ParentForest D h) (y : V) (hy : y ∈ D)
    (i : ℕ) (lt : i < f.lev y) :
    ∃ x ∈ D, ReflTransGen f.edge x y ∧ f.lev x = i := by
  induction k : f.lev y using Nat.strong_induction_on generalizing y with
  | h k ih =>
    obtain ⟨z,p⟩ := f.prev y hy (by omega)
    have dz := f.step z y p
    have hz := (f.inside z y p).1
    by_cases eq : f.lev z = i
    · exact ⟨z,hz,.tail .refl p,eq⟩
    obtain ⟨x,hx,r,e⟩ := ih (f.lev z) (by omega) z hz (by omega) rfl
    exact ⟨x,hx,.tail r p,e⟩

def ParentForest.toAncestor (f : ParentForest D h) : Forest D h where
  anc := ReflTransGen f.edge
  lev := f.lev
  refl := fun _ _ ↦ .refl
  trans := fun _ _ _ _ _ _ ↦ ReflTransGen.trans
  chain := fun _ _ _ _ _ _ ↦ f.comparable
  strict := fun _ _ _ _ e ne ↦ (f.order e).resolve_left ne
  levels := f.allLevels
  height := f.height
  edges := f.covers

theorem parent_iff (D : Set V) (h : ℕ) :
    Nonempty (ParentForest D h) ↔ Nonempty (Forest D h) :=
  ⟨fun ⟨p⟩ ↦ ⟨p.toAncestor⟩,fun ⟨f⟩ ↦ ⟨f.toParent⟩⟩

theorem parentDepth_eq (D : Set V) : parentDepth D = treeDepth D := by
  unfold parentDepth treeDepth
  congr 1
  ext h
  exact parent_iff D h

end Ladder
