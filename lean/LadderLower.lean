import LadderPath

/-!
# The lower bound

If both end blocks missed at most one palette colour, they would have opposite unique
vertices. Join the punctured blocks and force every colour on the joined path to repeat.
-/

namespace Ladder

/-- Two distinct labels in the same supplied palette are absent on the block. -/
def Saves (D : Set V) (c : V → ℕ) (S : Finset ℕ) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ (∀ v ∈ D, c v ≠ i) ∧ (∀ v ∈ D, c v ≠ j)

theorem hasOther {D : Set V} {c : V → ℕ} {S : Finset ℕ} (bad : ¬ Saves D c S)
    {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hne : j ≠ i) (miss : ∀ v ∈ D, c v ≠ i) :
    ∃ v ∈ D, c v = j := by
  by_contra h
  exact bad ⟨i,hi,j,hj,Ne.symm hne,miss,fun v hv e ↦ h ⟨v,hv,e⟩⟩

/-- In the only difficult placement, x is on the left and y on the right. -/
theorem opposite {a m b n d : ℕ} (hm : 0 < m) (hd : d=1 ∨ d=2)
    (hb : b=a+m+d) (hn : n=2*m+d)
    {c : V → ℕ} {S : Finset ℕ} (lin : Linear (band a n) c)
    (uses : ∀ v ∈ band a n, c v ∈ S)
    (l : ¬ Saves (band a m) c S) (r : ¬ Saves (band b m) c S)
    {x y : V} (hx : x ∈ band a m) (hy : y ∈ band b m)
    (ux : ∀ z ∈ band a n, c z = c x → z = x)
    (uy : ∀ z ∈ band a n, c z = c y → z = y) : False := by
  have left : band a m ⊆ band a n := by intro v; simp only [inBand]; omega
  have right : band b m ⊆ band a n := by intro v; simp only [inBand]; omega
  have apart : ∀ v ∈ band a m, v ∉ band b m := by simp only [inBand]; intros; omega
  obtain ⟨D,sub,dx,dy,ld,rd,u,v,route⟩ := traverse hm hd hb hn x y hx hy
  obtain ⟨z,hz,single⟩ := lin.onRoute sub route
  have zx : c z ≠ c x := fun eq ↦ dx (ux z (sub hz) eq ▸ hz)
  have zy : c z ≠ c y := fun eq ↦ dy (uy z (sub hz) eq ▸ hz)
  have ml : ∀ w ∈ band a m, c w ≠ c y :=
    fun w hw eq ↦ apart w hw ((uy w (left hw) eq).symm ▸ hy)
  have mr : ∀ w ∈ band b m, c w ≠ c x :=
    fun w hw eq ↦ apart w ((ux w (right hw) eq).symm ▸ hx) hw
  obtain ⟨p,hp,ep⟩ := hasOther l (uses y (right hy)) (uses z (sub hz)) zy ml
  obtain ⟨q,hq,eq⟩ := hasOther r (uses x (left hx)) (uses z (sub hz)) zx mr
  have pd := ld (show p ∈ band a m \ {x} from ⟨hp,fun (h : p=x) ↦ zx (h ▸ ep.symm)⟩)
  have qd := rd (show q ∈ band b m \ {y} from ⟨hq,fun (h : q=y) ↦ zy (h ▸ eq.symm)⟩)
  have pq := (single p pd ep).trans (single q qd eq).symm
  exact apart p hp (pq.symm ▸ hq)

/-- One of the fixed end blocks saves two labels. The saved labels need not both be
globally unique. -/
theorem extraction {a m b n d : ℕ} (hm : 0 < m) (hd : d=1 ∨ d=2)
    (hb : b=a+m+d) (hn : n=2*m+d)
    {c : V → ℕ} {S : Finset ℕ} (lin : Linear (band a n) c)
    (uses : ∀ v ∈ band a n, c v ∈ S) :
    Saves (band a m) c S ∨ Saves (band b m) c S := by
  apply Classical.byContradiction
  intro h
  have l : ¬ Saves (band a m) c S := fun hl ↦ h (.inl hl)
  have r : ¬ Saves (band b m) c S := fun hr ↦ h (.inr hr)
  obtain ⟨x,hx,y,hy,ne,ux,uy⟩ := twoSingles (by omega) lin
  have left : band a m ⊆ band a n := by intro v; simp only [inBand]; omega
  have right : band b m ⊆ band a n := by intro v; simp only [inBand]; omega
  have apart : ∀ v ∈ band a m, v ∉ band b m := by simp only [inBand]; intros; omega
  by_cases xl : x ∈ band a m
  · have miss : ∀ v ∈ band b m, c v ≠ c x :=
      fun v hv e ↦ apart x xl (ux v (right hv) e ▸ hv)
    obtain ⟨v,hv,e⟩ := hasOther r (uses x hx) (uses y hy) (Ne.symm ne) miss
    have yr : y ∈ band b m := uy v (right hv) e ▸ hv
    exact opposite hm hd hb hn lin uses l r xl yr ux uy
  · have miss : ∀ v ∈ band a m, c v ≠ c x :=
      fun v hv e ↦ xl (ux v (left hv) e ▸ hv)
    obtain ⟨v,hv,e⟩ := hasOther l (uses x hx) (uses y hy) (Ne.symm ne) miss
    have yl : y ∈ band a m := uy v (left hv) e ▸ hv
    have miss' : ∀ w ∈ band b m, c w ≠ c y :=
      fun w hw e' ↦ apart y yl (uy w (right hw) e' ▸ hw)
    obtain ⟨w,hw,e'⟩ := hasOther r (uses y hy) (uses x hx) ne miss'
    have xr : x ∈ band b m := ux w (right hw) e' ▸ hw
    exact opposite hm hd hb hn lin uses l r yl xr uy ux

theorem reducePalette {D : Set V} {S : Finset ℕ} {c : V → ℕ}
    (saves : Saves D c S) (uses : ∀ v ∈ D, c v ∈ S) :
    ∃ T : Finset ℕ, T.card + 2 = S.card ∧ ∀ v ∈ D, c v ∈ T := by
  obtain ⟨i,hi,j,hj,ne,mi,mj⟩ := saves
  have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm ne,hj⟩
  refine ⟨(S.erase i).erase j,?_,fun v hv ↦
    Finset.mem_erase.mpr ⟨mj v hv,Finset.mem_erase.mpr ⟨mi v hv,uses v hv⟩⟩⟩
  have pos := Finset.card_pos.mpr ⟨j,hj'⟩
  rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi]
  rw [Finset.card_erase_of_mem hi] at pos
  omega

/-- The two base cases are proved from paths, without a ranking formula. -/
theorem baseBound {a n : ℕ} (hn : 0 < n) (small : n ≤ 2) {c : V → ℕ}
    {S : Finset ℕ} (lin : Linear (band a n) c) (uses : ∀ v ∈ band a n, c v ∈ S) :
    U n ≤ S.card := by
  obtain ⟨x,hx,y,hy,ne,ux,uy⟩ := twoSingles hn lin
  have hi := uses x hx
  have hj : c y ∈ S.erase (c x) := Finset.mem_erase.mpr ⟨Ne.symm ne,uses y hy⟩
  have pos := Finset.card_pos.mpr ⟨c y,hj⟩
  rw [Finset.card_erase_of_mem hi] at pos
  rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
  · rw [u_one]; omega
  · have spare : ∃ z ∈ band a 2, z ≠ x ∧ z ≠ y := by
      by_cases a₁ : (a,false) = x ∨ (a,false) = y
      · by_cases a₂ : (a,true) = x ∨ (a,true) = y
        · refine ⟨(a+1,false),by simp,?_⟩
          rcases a₁ with h₁|h₁ <;> rcases a₂ with h₂|h₂ <;> grind only
        · exact ⟨(a,true),by simp,not_or.mp a₂⟩
      · exact ⟨(a,false),by simp,not_or.mp a₁⟩
    obtain ⟨z,hz,zx,zy⟩ := spare
    have hz' : c z ∈ (S.erase (c x)).erase (c y) :=
      Finset.mem_erase.mpr ⟨fun e ↦ zy (uy z hz e),
        Finset.mem_erase.mpr ⟨fun e ↦ zx (ux z hz e),uses z hz⟩⟩
    have big := Finset.card_pos.mpr ⟨c z,hz'⟩
    rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi] at big
    rw [u_two]; omega

theorem lower {n : ℕ} (hn : 0 < n) (a : ℕ) (c : V → ℕ) (S : Finset ℕ)
    (lin : Linear (band a n) c) (uses : ∀ v ∈ band a n, c v ∈ S) :
    U n ≤ S.card := by
  induction n using Nat.strong_induction_on generalizing a S with
  | h n ih =>
    by_cases small : n ≤ 2
    · exact baseBound hn small lin uses
    let m := (n-1)/2
    let d := n-2*m
    let b := a+m+d
    have hm : 0 < m := by unfold m; omega
    have dm : d=1 ∨ d=2 := by unfold d m; omega
    have eq : n=2*m+d := by unfold d m; omega
    have substep (t : ℕ) (sub : band t m ⊆ band a n) (save : Saves (band t m) c S) :
        U n ≤ S.card := by
      obtain ⟨T,card,col⟩ := reducePalette save fun v hv ↦ uses v (sub hv)
      have val := ih m (by omega) hm t T (lin.restrict sub) col
      rw [u_step hm (by omega : n = 2*m+1 ∨ n = 2*m+2)]
      omega
    rcases extraction hm dm (rfl : b=a+m+d) eq lin uses with h|h
    · exact substep a (by intro v; simp only [inBand]; omega) h
    · exact substep b (by intro v; simp only [inBand]; unfold b; omega) h

end Ladder
