import LadderForest

/-!
# The upper bound with two supported end leaves

Use a hereditary strengthened induction hypothesis. It allows the left and right end
corners to carry additional leaves, in the same row for odd widths and opposite rows
for even widths. At the zero boundary, a non-existent outside vertex is simply absent.
-/

namespace Ladder

/-- The core interval, plus up to one extra vertex at each end. -/
def pad (a n : ℕ) (r s : Bool) : Set V :=
  {v | (v.1+1 = a ∧ v.2 = r) ∨ (a ≤ v.1 ∧ v.1 < a+n) ∨ (v.1 = a+n ∧ v.2 = s)}

/-- Pairs of supported rows depend on the parity of the width. -/
def Rows (n : ℕ) (r s : Bool) : Prop := r = s ↔ n % 2 = 1

theorem rowsExist (n : ℕ) (r : Bool) : ∃ s, Rows n r s := by
  by_cases h : n%2=1
  · exact ⟨r,by simp [Rows,h]⟩
  · exact ⟨!r,by simp [Rows,h]⟩

theorem Rows.rev {n : ℕ} {r s : Bool} (h : Rows n r s) : Rows n s r :=
  Eq.comm.trans h

theorem Rows.mirror {n : ℕ} {r s : Bool} (h : Rows n r s) : Rows n (!s) (!r) := by
  simpa [Rows] using h.rev

theorem oneColumn {a : ℕ} {r : Bool} {D : Set V} (sub : D ⊆ pad a 1 r r) :
    Fits D 2 := by
  apply graft (a,r)
  refine isolated (by decide) ?_
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj
  have pi := sub hi.1
  have pj := sub hj.1
  have ni : (i,u) ≠ (a,r) := hi.2
  have nj : (j,v) ≠ (a,r) := hj.2
  cases r <;> cases u <;> cases v <;> simp [pad,Adj] at pi pj ni nj ⊢ <;> omega

theorem twoColumns {a : ℕ} {r : Bool} {D : Set V} (sub : D ⊆ pad a 2 r (!r)) :
    Fits D 3 := by
  apply graft (a,r)
  apply graft (a+1,!r)
  refine isolated (by decide) ?_
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj
  have pi := sub hi.1.1
  have pj := sub hj.1.1
  have ni : (i,u) ≠ (a,r) := hi.1.2
  have nj : (j,v) ≠ (a,r) := hj.1.2
  have mi : (i,u) ≠ (a+1,!r) := hi.2
  have mj : (j,v) ≠ (a+1,!r) := hj.2
  cases r <;> cases u <;> cases v <;>
    simp [pad,Adj] at pi pj ni nj mi mj ⊢ <;> omega

/-- The induction invariant on every subset of a padded ladder. -/
def Supported (n : ℕ) : Prop :=
  ∀ (a : ℕ) (r s : Bool), Rows n r s → ∀ D : Set V, D ⊆ pad a n r s → Fits D (U n)

theorem oddStep {m : ℕ} (hm : 0 < m) (ih : Supported m) : Supported (2*m+1) := by
  intro a r s rows D sub
  have rs : r = s := rows.mpr (by omega)
  subst s
  obtain ⟨q,rq⟩ := rowsExist m r
  rw [u_step hm (.inl rfl)]
  let z := a+m
  apply graft (z,false)
  apply graft (z,true)
  let E := (D \ {(z,false)}) \ {(z,true)}
  have away (v : V) (hv : v ∈ E) : v.1 ≠ z := by
    rcases v with ⟨j,b⟩
    cases b <;> simp [E] at hv <;> exact hv.2
  apply forestUnion (fun v ↦ v.1 < z)
  · intro x hx y hy xy
    have nx := away x hx
    have ny := away y hy
    unfold Adj at xy
    omega
  · apply ih a r q rq
    intro v hv
    have h := sub hv.1.1.1
    have t : v.1 < a+m := hv.2
    simp only [pad,Set.mem_ofPred_eq] at h ⊢
    grind only
  · apply ih (a+m+1) q r rq.rev
    intro v hv
    have h := sub hv.1.1.1
    have t : ¬v.1 < a+m := hv.2
    have g : v.1 ≠ a+m := away v hv.1
    simp only [pad,Set.mem_ofPred_eq] at h ⊢
    grind only

theorem evenStep {m : ℕ} (hm : 0 < m) (ih : Supported m) : Supported (2*m+2) := by
  intro a r s rows D sub
  have rs : s = !r := by
    have ne : r ≠ s := fun e ↦ by have := rows.mp e; omega
    cases r <;> cases s <;> simp_all
  subst s
  obtain ⟨q,rq⟩ := rowsExist m r
  rw [u_step hm (.inr rfl)]
  let z := a+m
  apply graft (z,!q)
  apply graft (z+1,q)
  let E := (D \ {(z,!q)}) \ {(z+1,q)}
  have atL (v : V) (hv : v ∈ E) (eq : v.1 = z) : v.2 = q := by
    have ne : v ≠ (z,!q) := hv.1.2
    rcases v with ⟨i,b⟩
    change i = z at eq
    subst i
    cases q <;> cases b <;> simp_all
  have atR (v : V) (hv : v ∈ E) (eq : v.1 = z+1) : v.2 = !q := by
    have ne : v ≠ (z+1,q) := hv.2
    rcases v with ⟨i,b⟩
    change i = z+1 at eq
    subst i
    cases q <;> cases b <;> simp_all
  apply forestUnion (fun v ↦ v.1 ≤ z)
  · intro x hx y hy xy
    rcases xy with ⟨e,_⟩ | ⟨e,f⟩
    · omega
    have clash : q ≠ !q := by simp
    constructor
    · intro hxz
      by_contra hyz
      exact clash ((atL x hx (by omega)).symm.trans (f.trans (atR y hy (by omega))))
    · intro hyz
      by_contra hxz
      exact clash ((atL y hy (by omega)).symm.trans (f.symm.trans (atR x hx (by omega))))
  · apply ih a r q rq
    intro v hv
    have h := sub hv.1.1.1
    have t : v.1 ≤ a+m := hv.2
    have g : v.1 = a+m → v.2 = q := atL v hv.1
    simp only [pad,Set.mem_ofPred_eq] at h ⊢
    grind only
  · apply ih (a+m+2) (!q) (!r) rq.mirror
    intro v hv
    have h := sub hv.1.1.1
    have t : ¬v.1 ≤ a+m := hv.2
    have g : v.1 = a+m+1 → v.2 = !q := atR v hv.1
    simp only [pad,Set.mem_ofPred_eq] at h ⊢
    grind only

theorem supported {n : ℕ} (hn : 0 < n) : Supported n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2
    · rcases (show n=1 ∨ n=2 by omega) with rfl|rfl
      · intro a r s h D sub
        obtain rfl := h.mpr (by decide)
        rw [u_one]
        exact oneColumn sub
      · intro a r s h D sub
        have ne : r ≠ s := fun e ↦ by have := h.mp e; omega
        have eq : s = !r := by cases r <;> cases s <;> simp_all
        subst s
        rw [u_two]
        exact twoColumns sub
    let m := (n-1)/2
    have hm : 0 < m := by unfold m; omega
    have recM := ih m (by unfold m; omega) hm
    have eq : n = 2*m+1 ∨ n = 2*m+2 := by unfold m; omega
    rcases eq with e|e
    · rw [e]; exact oddStep hm recM
    · rw [e]; exact evenStep hm recM

theorem upper {n : ℕ} (hn : 0 < n) (a : ℕ) : Fits (band a n) (U n) := by
  obtain ⟨s,hs⟩ := rowsExist n false
  exact supported hn a false s hs _ fun _ hv ↦ .inr (.inl hv)

end Ladder
