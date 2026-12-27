import LadderBase

/-!
# Three elementary constructions of actual ancestor forests

Isolated vertices can all be roots. A deleted vertex can be restored as a common root.
Regions without edges between them can keep their own forests in disjoint union.
-/

namespace Ladder

abbrev Fits (D : Set V) (h : ℕ) := Nonempty (Forest D h)

variable {D : Set V} {h : ℕ}

theorem isolated (pos : 0 < h) (no : ∀ x ∈ D, ∀ y ∈ D, ¬ Adj x y) : Fits D h := by
  refine ⟨⟨Eq, fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ Eq.trans,
    ?_,?_,?_,fun _ _ ↦ pos,?_⟩⟩
  · exact fun _ _ _ _ _ _ p q ↦ .inl (p.trans q.symm)
  · exact fun _ _ _ _ e ne ↦ (ne e).elim
  · exact fun _ _ _ lt ↦ (Nat.not_lt_zero _ lt).elim
  · exact fun x hx y hy e ↦ (no x hx y hy e).elim

theorem raiseHeight (w : Fits D h) : Fits D (h+1) := by
  obtain ⟨f⟩ := w
  exact ⟨{ f with height := fun v hv ↦ Nat.lt_succ_of_lt (f.height v hv) }⟩

/-- Adjoin a root if present. If absent, only increase the bound. -/
theorem graft (r : V) (w : Fits (D \ {r}) h) : Fits D (h+1) := by
  by_cases hr : r ∈ D
  case neg =>
    have eq : D \ {r} = D := by
      ext x
      exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,fun (e : x=r) ↦ hr (e ▸ h)⟩⟩
    rw [eq] at w
    exact raiseHeight w
  obtain ⟨f⟩ := w
  let R := fun x y : V ↦ x = r ∨ x ≠ r ∧ y ≠ r ∧ f.anc x y
  let L := fun x : V ↦ if x = r then 0 else f.lev x + 1
  refine ⟨⟨R,L,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    by_cases e : x = r
    · exact .inl e
    · exact .inr ⟨e,e,f.refl x ⟨hx,e⟩⟩
  · intro x hx y hy z hz xy yz
    rcases xy with e|⟨nx,ny,xy⟩
    · exact .inl e
    rcases yz with e|⟨_,nz,yz⟩
    · exact (ny e).elim
    exact .inr ⟨nx,nz,f.trans x ⟨hx,nx⟩ y ⟨hy,ny⟩ z ⟨hz,nz⟩ xy yz⟩
  · intro x hx y hy z hz xz yz
    rcases xz with e|⟨nx,nz,xz⟩
    · exact .inl (.inl e)
    rcases yz with e|⟨ny,_,yz⟩
    · exact .inr (.inl e)
    rcases f.chain x ⟨hx,nx⟩ y ⟨hy,ny⟩ z ⟨hz,nz⟩ xz yz with a|b
    · exact .inl (.inr ⟨nx,ny,a⟩)
    · exact .inr (.inr ⟨ny,nx,b⟩)
  · intro x hx y hy xy ne
    rcases xy with e|⟨nx,ny,xy⟩
    · subst x
      simp [L,Ne.symm ne]
    · simpa [L,nx,ny] using f.strict x ⟨hx,nx⟩ y ⟨hy,ny⟩ xy ne
  · intro y hy i lt
    by_cases ny : y = r
    · simp [L,ny] at lt
    cases i with
    | zero => exact ⟨r,hr,.inl rfl,by simp [L]⟩
    | succ j =>
      have small : j < f.lev y := by simpa [L,ny] using lt
      obtain ⟨x,hx,xy,eq⟩ := f.levels y ⟨hy,ny⟩ j small
      have nx : x ≠ r := hx.2
      exact ⟨x,hx.1,.inr ⟨nx,ny,xy⟩,by simp [L,nx,eq]⟩
  · intro x hx
    by_cases e : x = r
    · simp [L,e]
    · simpa [L,e] using f.height x ⟨hx,e⟩
  · intro x hx y hy edge
    by_cases nx : x = r
    · exact .inl (.inl nx)
    by_cases ny : y = r
    · exact .inr (.inl ny)
    rcases f.edges x ⟨hx,nx⟩ y ⟨hy,ny⟩ edge with xy|yx
    · exact .inl (.inr ⟨nx,ny,xy⟩)
    · exact .inr (.inr ⟨ny,nx,yx⟩)

/-- Union along a cut which no remaining edge crosses. -/
theorem forestUnion (P : V → Prop)
    (no : ∀ x ∈ D, ∀ y ∈ D, Adj x y → (P x ↔ P y))
    (left : Fits {v ∈ D | P v} h) (right : Fits {v ∈ D | ¬ P v} h) : Fits D h := by
  classical
  obtain ⟨f⟩ := left
  obtain ⟨g⟩ := right
  let R := fun x y : V ↦ (P x ∧ P y ∧ f.anc x y) ∨ (¬ P x ∧ ¬ P y ∧ g.anc x y)
  let L := fun x : V ↦ if P x then f.lev x else g.lev x
  refine ⟨⟨R,L,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    by_cases px : P x
    · exact .inl ⟨px,px,f.refl x ⟨hx,px⟩⟩
    · exact .inr ⟨px,px,g.refl x ⟨hx,px⟩⟩
  · intro x hx y hy z hz xy yz
    rcases xy with ⟨px,py,r⟩|⟨px,py,r⟩ <;> rcases yz with ⟨qy,pz,t⟩|⟨qy,pz,t⟩
    · exact .inl ⟨px,pz,f.trans x ⟨hx,px⟩ y ⟨hy,py⟩ z ⟨hz,pz⟩ r t⟩
    · exact (qy py).elim
    · exact (py qy).elim
    · exact .inr ⟨px,pz,g.trans x ⟨hx,px⟩ y ⟨hy,py⟩ z ⟨hz,pz⟩ r t⟩
  · intro x hx y hy z hz xz yz
    rcases xz with ⟨px,pz,r⟩|⟨px,pz,r⟩ <;> rcases yz with ⟨py,qz,t⟩|⟨py,qz,t⟩
    · rcases f.chain x ⟨hx,px⟩ y ⟨hy,py⟩ z ⟨hz,pz⟩ r t with a|b
      · exact .inl (.inl ⟨px,py,a⟩)
      · exact .inr (.inl ⟨py,px,b⟩)
    · exact (qz pz).elim
    · exact (pz qz).elim
    · rcases g.chain x ⟨hx,px⟩ y ⟨hy,py⟩ z ⟨hz,pz⟩ r t with a|b
      · exact .inl (.inr ⟨px,py,a⟩)
      · exact .inr (.inr ⟨py,px,b⟩)
  · intro x hx y hy xy ne
    rcases xy with ⟨px,py,r⟩|⟨px,py,r⟩
    · simpa [L,px,py] using f.strict x ⟨hx,px⟩ y ⟨hy,py⟩ r ne
    · simpa [L,px,py] using g.strict x ⟨hx,px⟩ y ⟨hy,py⟩ r ne
  · intro y hy i lt
    by_cases py : P y
    · obtain ⟨x,hx,r,e⟩ := f.levels y ⟨hy,py⟩ i (by simpa [L,py] using lt)
      have px : P x := hx.2
      exact ⟨x,hx.1,.inl ⟨px,py,r⟩,by simp [L,px,e]⟩
    · obtain ⟨x,hx,r,e⟩ := g.levels y ⟨hy,py⟩ i (by simpa [L,py] using lt)
      have px : ¬ P x := hx.2
      exact ⟨x,hx.1,.inr ⟨px,py,r⟩,by simp [L,px,e]⟩
  · intro x hx
    by_cases px : P x
    · simpa [L,px] using f.height x ⟨hx,px⟩
    · simpa [L,px] using g.height x ⟨hx,px⟩
  · intro x hx y hy edge
    have iff := no x hx y hy edge
    by_cases px : P x
    · have py := iff.mp px
      rcases f.edges x ⟨hx,px⟩ y ⟨hy,py⟩ edge with r|r
      · exact .inl (.inl ⟨px,py,r⟩)
      · exact .inr (.inl ⟨py,px,r⟩)
    · have py := mt iff.mpr px
      rcases g.edges x ⟨hx,px⟩ y ⟨hy,py⟩ edge with r|r
      · exact .inl (.inr ⟨px,py,r⟩)
      · exact .inr (.inr ⟨py,px,r⟩)

end Ladder
