import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Chain
import Mathlib.Order.Lattice.Nat

/-!
# Two-row ladders: definitions

Columns are natural numbers and the two rows are Booleans. All predicates are restricted to
their specified vertex sets. A path is a nonempty, duplicate-free list with adjacent
consecutive entries. Comparability in a rooted forest is required for every edge.
-/

namespace Ladder

abbrev V := ℕ × Bool

/-- The translated ladder occupying n consecutive columns from a. -/
def band (a n : ℕ) : Set V := {v | a ≤ v.1 ∧ v.1 < a + n}

@[simp] theorem inBand {v : V} {a n : ℕ} :
    v ∈ band a n ↔ a ≤ v.1 ∧ v.1 < a + n := Iff.rfl

/-- Vertical rungs and horizontal unit steps, with no diagonals. -/
def Adj (v w : V) : Prop :=
  (v.1 = w.1 ∧ v.2 ≠ w.2) ∨ ((v.1 + 1 = w.1 ∨ w.1 + 1 = v.1) ∧ v.2 = w.2)

/-- The linear colouring test on all nonempty simple paths, including paths with chords. -/
def Linear (D : Set V) (c : V → ℕ) : Prop :=
  ∀ p : List V, p ≠ [] → p.Nodup → p.IsChain Adj → (∀ x ∈ p, x ∈ D) →
    ∃ x ∈ p, ∀ y ∈ p, c y = c x → y = x

/-- At most q colours. The supplied palette may include unused labels. -/
def Colourable (D : Set V) (q : ℕ) : Prop :=
  ∃ (c : V → ℕ) (S : Finset ℕ), Linear D c ∧ (∀ x ∈ D, c x ∈ S) ∧ S.card ≤ q

noncomputable def linearNumber (D : Set V) : ℕ := sInf {q | Colourable D q}

/-- Ancestor order of a rooted forest on D, with *zero*-based levels.
At each vertex the ancestors form a chain, with one vertex at each smaller level.
Thus a root alone has height one. An edge must be covered by the ancestor closure. -/
structure Forest (D : Set V) (h : ℕ) where
  anc : V → V → Prop
  lev : V → ℕ
  refl : ∀ x ∈ D, anc x x
  trans : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, anc x y → anc y z → anc x z
  chain : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, anc x z → anc y z → anc x y ∨ anc y x
  strict : ∀ x ∈ D, ∀ y ∈ D, anc x y → x ≠ y → lev x < lev y
  levels : ∀ y ∈ D, ∀ i < lev y, ∃ x ∈ D, anc x y ∧ lev x = i
  height : ∀ x ∈ D, lev x < h
  edges : ∀ x ∈ D, ∀ y ∈ D, Adj x y → anc x y ∨ anc y x

noncomputable def treeDepth (D : Set V) : ℕ := sInf {h | Nonempty (Forest D h)}

/-- The value under test. Zero is an unused extension at the empty graph. -/
def U (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 2 else if n = 2 then 3 else U ((n-1)/2) + 2
termination_by n
decreasing_by omega

@[simp] theorem u_one : U 1 = 2 := by rw [U]; decide
@[simp] theorem u_two : U 2 = 3 := by rw [U]; decide

theorem u_step {n m : ℕ} (hm : 0 < m) (hn : n = 2*m+1 ∨ n = 2*m+2) :
    U n = U m + 2 := by
  rw [U, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (n-1)/2 = m by omega]

theorem Linear.restrict {D E : Set V} {c : V → ℕ} (h : Linear D c) (s : E ⊆ D) :
    Linear E c :=
  fun p ne nd ch inside ↦ h p ne nd ch fun x hx ↦ s (inside x hx)

/-- Every path in the closure has a vertex that is an ancestor of all its vertices. -/
theorem Forest.pathTop {D : Set V} {h : ℕ} (f : Forest D h) (p : List V)
    (ne : p ≠ []) (ch : p.IsChain Adj) (inside : ∀ x ∈ p, x ∈ D) :
    ∃ x ∈ p, ∀ y ∈ p, f.anc x y := by
  induction p with
  | nil => contradiction
  | cons v t ih =>
    have hv := inside v (by simp)
    cases t with
    | nil => exact ⟨v, by simp, by simpa using f.refl v hv⟩
    | cons w l =>
      obtain ⟨e,ct⟩ := List.isChain_cons_cons.mp ch
      have it : ∀ x ∈ w :: l, x ∈ D := fun x hx ↦ inside x (List.mem_cons_of_mem v hx)
      obtain ⟨x,hx,xt⟩ := ih (by simp) ct it
      have hw := it w (by simp)
      have dx := it x hx
      have xw := xt w (by simp)
      have pair : f.anc v x ∨ f.anc x v := by
        rcases f.edges v hv w hw e with vw | wv
        · exact f.chain v hv x dx w hw vw xw
        · exact .inr (f.trans x dx w hw v hv xw wv)
      rcases pair with vx | xv
      · refine ⟨v, by simp, fun y hy ↦ ?_⟩
        rcases List.mem_cons.mp hy with rfl | ht
        · exact f.refl _ hv
        · exact f.trans v hv x dx y (it y ht) vx (xt y ht)
      · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy ↦ ?_⟩
        rcases List.mem_cons.mp hy with rfl | ht
        · exact xv
        · exact xt y ht

/-- Depth colouring works for the original simple-path predicate. -/
theorem Forest.toColourable {D : Set V} {h : ℕ} (f : Forest D h) : Colourable D h := by
  refine ⟨f.lev, Finset.range h, ?_, fun x hx ↦ Finset.mem_range.mpr (f.height x hx),
    by simp⟩
  intro p ne _ ch inside
  obtain ⟨x,hx,top⟩ := f.pathTop p ne ch inside
  refine ⟨x,hx,fun y hy eq ↦ ?_⟩
  by_contra hne
  have lt := f.strict x (inside x hx) y (inside y hy) (top y hy) (Ne.symm hne)
  exact (Nat.ne_of_lt lt) eq.symm

end Ladder
