import LadderBase

/-!
# Paths with prescribed vertex sets in a two-row ladder

Glue disjoint traces only at adjacent ends. A single missing vertex is allowed at any
position, including either boundary column. In the gap between the two end blocks it
is permissible to skip vertices.
-/

namespace Ladder

/-- A genuine list path visiting exactly D, from u to v. -/
def Route (D : Set V) (u v : V) : Prop :=
  ∃ p : List V, p.Nodup ∧ p.IsChain Adj ∧ p.head? = some u ∧ p.getLast? = some v ∧
    ∀ z, z ∈ p ↔ z ∈ D

theorem Route.join {A B D : Set V} {u v w x : V}
    (f : Route A u v) (g : Route B w x) (edge : Adj v w)
    (separate : ∀ z ∈ A, z ∉ B) (cover : ∀ z, z ∈ D ↔ z ∈ A ∨ z ∈ B) :
    Route D u x := by
  obtain ⟨p,np,cp,hp,lp,mp⟩ := f
  obtain ⟨q,nq,cq,hq,lq,mq⟩ := g
  have ne : p ≠ [] := by intro e; simp [e] at hp
  have nf : q ≠ [] := by intro e; simp [e] at hq
  refine ⟨p ++ q, List.nodup_append.mpr ⟨np,nq,?_⟩, cp.append cq ?_,
    (List.head?_append_of_ne_nil _ ne).trans hp,
    (List.getLast?_append_of_ne_nil _ nf).trans lq, ?_⟩
  · rintro y hy z hz rfl
    exact separate _ ((mp _).mp hy) ((mq _).mp hz)
  · simpa only [lp,hq,Option.mem_def,Option.some.injEq,forall_eq'] using edge
  · intro z
    rw [List.mem_append,mp,mq,cover]

theorem Route.single (x : V) : Route {x} x x :=
  ⟨[x], by simp, by simp, rfl, rfl, by simp⟩

theorem Route.change {D E : Set V} {x y : V} (h : Route D x y)
    (he : ∀ v, v ∈ E ↔ v ∈ D) : Route E x y := by
  rwa [show E = D by ext v; exact he v]

theorem column (a : ℕ) (r : Bool) : Route (band a 1) (a,r) (a,!r) := by
  refine ⟨[(a,r),(a,!r)], by simp, List.isChain_pair.mpr (.inl ⟨rfl, by simp⟩),
    rfl,rfl,?_⟩
  rintro ⟨j,s⟩
  have iff : (a ≤ j ∧ j < a + 1) ↔ j = a := by omega
  cases r <;> cases s <;> simp [iff]

theorem stepEdge {a b : ℕ} (eq : a+1=b) (r : Bool) : Adj (a,r) (b,r) :=
  .inr ⟨.inl eq,rfl⟩

theorem fullRun (a k : ℕ) (r : Bool) :
    ∃ s, Route (band a (k+1)) (a,r) (a+k,s) := by
  induction k generalizing a r with
  | zero => exact ⟨!r,column a r⟩
  | succ k ih =>
    obtain ⟨s,f⟩ := ih (a+1) (!r)
    refine ⟨s, ?_⟩
    rw [show a + k.succ = a+1+k by omega]
    apply (column a r).join f (stepEdge rfl _)
    · simp only [inBand]; intros; omega
    · simp only [inBand]; intros; omega

/-- Cover an entire band except e. When e is outside the band the statement still holds. -/
theorem punctured (a k : ℕ) (e : V) :
    ∃ r s, Route (band a (k+1) \ {e}) (a,r) (a+k,s) := by
  induction k generalizing a with
  | zero =>
    by_cases he : e.1 = a
    · refine ⟨!e.2,!e.2,(Route.single (a,!e.2)).change ?_⟩
      rintro ⟨j,t⟩
      obtain ⟨i,b⟩ := e
      change i = a at he
      subst i
      have iff : (a ≤ j ∧ j < a + 1) ↔ j = a := by omega
      cases b <;> cases t <;> simp [iff]
    · refine ⟨false,true,(column a false).change ?_⟩
      intro v
      simp only [Set.mem_sdiff,Set.mem_singleton_iff,inBand]
      constructor
      · exact And.left
      · exact fun h ↦ ⟨h, fun eq ↦ by subst v; omega⟩
  | succ k ih =>
    rw [show a + k.succ = a+1+k by omega]
    by_cases he : e.1 = a
    · obtain ⟨s,g⟩ := fullRun (a+1) k (!e.2)
      refine ⟨!e.2,s,(Route.single (a,!e.2)).join g (stepEdge rfl _) ?_ ?_⟩
      · simp only [Set.mem_singleton_iff,inBand]; rintro v rfl; simp
      · rintro ⟨j,t⟩
        obtain ⟨i,b⟩ := e
        change i = a at he
        subst i
        cases b <;> cases t <;> simp <;> omega
    · obtain ⟨r,s,g⟩ := ih (a+1)
      refine ⟨!r,s,(column a (!r)).join g ?_ ?_ ?_⟩
      · simp only [Bool.not_not]; exact stepEdge rfl _
      · simp only [Set.mem_sdiff,Set.mem_singleton_iff,inBand]; intros; omega
      · intro z
        simp only [Set.mem_sdiff,Set.mem_singleton_iff,inBand]
        by_cases eq : z=e
        · subst z; simp; omega
        · simp only [eq,not_false_eq_true,and_true]; omega

/-- Cross one column, changing row only when the two requested rows differ. -/
theorem oneBridge (a : ℕ) (r s : Bool) :
    ∃ D ⊆ band a 1, Route D (a,r) (a,s) := by
  by_cases e : s = r
  · subst s
    exact ⟨{(a,r)}, by simp, Route.single _⟩
  · have ne : s = !r := by cases r <;> cases s <;> simp_all
    exact ⟨band a 1,Set.Subset.rfl,ne.symm ▸ column a r⟩

theorem bridge {d : ℕ} (hd : d=1 ∨ d=2) (a : ℕ) (r s : Bool) :
    ∃ D ⊆ band a d, Route D (a,r) (a+d-1,s) := by
  obtain ⟨D,hD,t⟩ := oneBridge a r s
  rcases hd with rfl | rfl
  · exact ⟨D,hD,t⟩
  · refine ⟨D ∪ {(a+1,s)}, ?_, ?_⟩
    · intro z hz
      rcases hz with h | h
      · have b := hD h
        simp only [inBand] at b ⊢
        omega
      · rw [Set.mem_singleton_iff] at h
        subst z; simp
    · apply t.join (Route.single (a+1,s)) (stepEdge rfl _)
      · intro z hz h
        rw [Set.mem_singleton_iff] at h
        subst z
        have bad := hD hz
        simp at bad
      · exact fun _ ↦ Iff.rfl

/-- A path with a prescribed support in a linearly coloured region has a unique colour. -/
theorem Linear.onRoute {E D : Set V} {u v : V} {c : V → ℕ}
    (lin : Linear E c) (sub : D ⊆ E) (rt : Route D u v) :
    ∃ x ∈ D, ∀ y ∈ D, c y = c x → y = x := by
  obtain ⟨p,nd,ch,h,_,mem⟩ := rt
  have ne : p ≠ [] := by intro e; simp [e] at h
  obtain ⟨x,hx,hc⟩ := lin p ne nd ch fun y hy ↦ sub ((mem y).mp hy)
  exact ⟨x,(mem x).mp hx,fun y hy ↦ hc y ((mem y).mpr hy)⟩

end Ladder

namespace Ladder

/-- Deleting a single globally unique vertex leaves a spanning path. -/
theorem twoSingles {a n : ℕ} (hn : 0 < n) {c : V → ℕ} (lin : Linear (band a n) c) :
    ∃ x ∈ band a n, ∃ y ∈ band a n, c x ≠ c y ∧
      (∀ z ∈ band a n, c z = c x → z = x) ∧ (∀ z ∈ band a n, c z = c y → z = y) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨_,p⟩ := fullRun a k true
  obtain ⟨x,hx,ux⟩ := lin.onRoute Set.Subset.rfl p
  obtain ⟨_,_,t⟩ := punctured a k x
  obtain ⟨y,hy,uy⟩ := lin.onRoute Set.sdiff_subset t
  have xy : c x ≠ c y := fun e ↦ hy.2 (ux y hy.1 e.symm)
  refine ⟨x,hx,y,hy.1,xy,ux,?_⟩
  intro z hz ez
  exact uy z ⟨hz,fun (h : z = x) ↦ xy (h ▸ ez)⟩ ez

/-- Concatenate both punctured blocks with a gap path. The gap need not be covered. -/
theorem traverse {a m b n d : ℕ} (hm : 0 < m) (hd : d=1 ∨ d=2)
    (hb : b=a+m+d) (hn : n=2*m+d) (x y : V)
    (hx : x ∈ band a m) (hy : y ∈ band b m) :
    ∃ D ⊆ band a n, x ∉ D ∧ y ∉ D ∧ band a m \ {x} ⊆ D ∧ band b m \ {y} ⊆ D ∧
      ∃ u v, Route D u v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨r,s,left⟩ := punctured a k x
  obtain ⟨t,u,right⟩ := punctured b k y
  obtain ⟨M,sub,mid⟩ := bridge hd (a + k.succ) s t
  let A := band a k.succ \ {x}
  let B := band b k.succ \ {y}
  have l : Route (A ∪ M) (a,r) (a + k.succ + d - 1,t) := by
    apply left.join mid (stepEdge rfl _)
    · intro z hz h
      have v := sub h
      have w := hz.1
      simp only [inBand] at v w
      omega
    · exact fun _ ↦ Iff.rfl
  have p : Route (A ∪ M ∪ B) (a,r) (b+k,u) := by
    apply l.join right (stepEdge (by omega) _)
    · intro z hz h
      have w := h.1
      simp only [inBand] at w
      rcases hz with f|g
      · have v := f.1; simp only [inBand] at v; omega
      · have v := sub g; simp only [inBand] at v; omega
    · exact fun _ ↦ Iff.rfl
  refine ⟨A ∪ M ∪ B,?_,?_,?_,fun _ h ↦ .inl (.inl h),fun _ h ↦ .inr h,_,_,p⟩
  · intro z hz
    simp only [inBand]
    rcases hz with (h|h)|h
    · have v := h.1; simp only [inBand] at v; omega
    · have v := sub h; simp only [inBand] at v; omega
    · have v := h.1; simp only [inBand] at v; omega
  · simp only [inBand] at hx
    rintro ((h|h)|h)
    · exact h.2 rfl
    · have v := sub h; simp only [inBand] at v; omega
    · have v := h.1; simp only [inBand] at v; omega
  · simp only [inBand] at hy
    rintro ((h|h)|h)
    · have v := h.1; simp only [inBand] at v; omega
    · have v := sub h; simp only [inBand] at v; omega
    · exact h.2 rfl

end Ladder
