import Ladder
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Direct translation to Mathlib's Cartesian product of two path graphs

The final statement uses a graph with vertex type Fin 2 × Fin n. No coordinate encoding,
padding or auxiliary premise appears in that statement. The rank fields in GraphForest are
exact levels in the ancestor order.
-/

namespace Ladder

open SimpleGraph

/-- Natural-number colours below q on the actual vertex type of G. -/
def GraphColourable {X : Type} (G : SimpleGraph X) (q : ℕ) : Prop :=
  ∃ c : X → ℕ, (∀ x, c x < q) ∧
    ∀ p : List X, p ≠ [] → p.Nodup → p.IsChain G.Adj →
      ∃ x ∈ p, ∀ y ∈ p, c y = c x → y = x

noncomputable def graphLinear {X : Type} (G : SimpleGraph X) : ℕ :=
  sInf {q | GraphColourable G q}

/-- A rooted forest on precisely X, containing all graph edges in its ancestor closure. -/
structure GraphForest {X : Type} (G : SimpleGraph X) (h : ℕ) where
  anc : X → X → Prop
  lev : X → ℕ
  refl : ∀ x, anc x x
  trans : ∀ x y z, anc x y → anc y z → anc x z
  chain : ∀ x y z, anc x z → anc y z → anc x y ∨ anc y x
  strict : ∀ x y, anc x y → x ≠ y → lev x < lev y
  levels : ∀ y, ∀ i < lev y, ∃ x, anc x y ∧ lev x = i
  height : ∀ x, lev x < h
  edges : ∀ x y, G.Adj x y → anc x y ∨ anc y x

noncomputable def graphDepth {X : Type} (G : SimpleGraph X) : ℕ :=
  sInf {h | Nonempty (GraphForest G h)}

abbrev ProductGrid (n : ℕ) := pathGraph 2 □ pathGraph n

/-- Exchange row/column order, and encode the two possible rows by a Boolean. -/
def encode {n : ℕ} (x : Fin 2 × Fin n) : V := (x.2.val,decide (x.1.val = 1))

def decode {n : ℕ} (hn : 0 < n) (v : V) : Fin 2 × Fin n :=
  (if v.2 then 1 else 0, if h : v.1 < n then ⟨v.1,h⟩ else ⟨0,hn⟩)

theorem encoded {n : ℕ} (x : Fin 2 × Fin n) : encode x ∈ band 0 n := by
  simp [encode]

theorem dec_enc {n : ℕ} (hn : 0 < n) (x : Fin 2 × Fin n) : decode hn (encode x) = x := by
  rcases x with ⟨r,i⟩
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl|rfl <;> simp [encode,decode]

theorem enc_dec {n : ℕ} (hn : 0 < n) (v : V) (hv : v ∈ band 0 n) :
    encode (decode hn v) = v := by
  rcases v with ⟨i,b⟩
  have h : i < n := by simpa using hv
  cases b <;> simp [decode,encode,h]

theorem encode_inj {n : ℕ} (hn : 0 < n) : Function.Injective (encode (n:=n)) :=
  Function.LeftInverse.injective (dec_enc hn)

theorem encode_edge {n : ℕ} (x y : Fin 2 × Fin n) :
    (ProductGrid n).Adj x y ↔ Adj (encode x) (encode y) := by
  rcases x with ⟨r,i⟩
  rcases y with ⟨s,j⟩
  have hr : r = 0 ∨ r = 1 := by omega
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;>
    simp [ProductGrid,boxProd_adj,pathGraph_adj,Adj,encode,Fin.ext_iff]

theorem decode_edge {n : ℕ} (hn : 0 < n) {v w : V}
    (hv : v ∈ band 0 n) (hw : w ∈ band 0 n) (e : Adj v w) :
    (ProductGrid n).Adj (decode hn v) (decode hn w) := by
  rwa [encode_edge, enc_dec hn v hv, enc_dec hn w hw]

theorem transportChain {n : ℕ} (p : List (Fin 2 × Fin n)) :
    (p.map encode).IsChain Adj ↔ p.IsChain (ProductGrid n).Adj := by
  rw [List.isChain_map]
  simp only [← encode_edge]

theorem productLower {n q : ℕ} (hn : 0 < n) (col : GraphColourable (ProductGrid n) q) :
    U n ≤ q := by
  obtain ⟨c,bound,paths⟩ := col
  have good : Linear (band 0 n) (c ∘ decode hn) := by
    intro p ne nd ch inside
    have same : (p.map (decode hn)).map encode = p := by
      rw [List.map_map]
      exact List.map_congr_left (g := id) (fun v hv ↦ enc_dec hn v (inside v hv)) |>.trans
        (List.map_id _)
    have nd' : (p.map (decode hn)).Nodup :=
      List.Nodup.of_map encode (by rwa [same])
    have ch' := (transportChain (p.map (decode hn))).mp (by rwa [same])
    obtain ⟨x,hx,unique⟩ := paths _ (by simpa using ne) nd' ch'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    refine ⟨z,hz,fun w hw e ↦ ?_⟩
    have eq := unique _ (List.mem_map_of_mem hw) e
    exact (enc_dec hn w (inside w hw)).symm.trans
      ((congrArg encode eq).trans (enc_dec hn z (inside z hz)))
  have low := lower hn 0 _ (Finset.range q) good
    (fun x _ ↦ Finset.mem_range.mpr (bound (decode hn x)))
  simpa using low

theorem productColouring {n h : ℕ} (hn : 0 < n) (f : Forest (band 0 n) h) :
    GraphColourable (ProductGrid n) h := by
  refine ⟨f.lev ∘ encode,fun v ↦ f.height _ (encoded v),?_⟩
  intro p ne nd ch
  have inside : ∀ v ∈ p.map encode, v ∈ band 0 n := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact encoded x
  obtain ⟨v,hv,top⟩ := f.pathTop _ (by simpa using ne) ((transportChain p).mpr ch) inside
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  refine ⟨x,hx,fun y hy e ↦ ?_⟩
  by_contra hne
  have neq : encode x ≠ encode y := fun t ↦ hne ((encode_inj hn t).symm)
  have lt := f.strict _ (encoded x) _ (encoded y) (top _ (List.mem_map_of_mem hy)) neq
  exact (Nat.ne_of_lt lt) e.symm

end Ladder

namespace Ladder

open SimpleGraph

/-- Restrict the order to the image of the product coordinates. -/
def Forest.toGrid {n h : ℕ} (hn : 0 < n) (f : Forest (band 0 n) h) :
    GraphForest (ProductGrid n) h where
  anc x y := f.anc (encode x) (encode y)
  lev x := f.lev (encode x)
  refl x := f.refl _ (encoded x)
  trans x y z := f.trans _ (encoded x) _ (encoded y) _ (encoded z)
  chain x y z := f.chain _ (encoded x) _ (encoded y) _ (encoded z)
  strict x y e ne := f.strict _ (encoded x) _ (encoded y) e (fun t ↦ ne (encode_inj hn t))
  levels y i lt := by
    obtain ⟨x,hx,r,t⟩ := f.levels _ (encoded y) i lt
    refine ⟨decode hn x,?_⟩
    rw [enc_dec hn x hx]
    exact ⟨r,t⟩
  height x := f.height _ (encoded x)
  edges x y e := f.edges _ (encoded x) _ (encoded y) ((encode_edge x y).mp e)

/-- Pull any product forest back to all vertices in the band, preserving its height. -/
def fromGrid {n h : ℕ} (hn : 0 < n) (f : GraphForest (ProductGrid n) h) :
    Forest (band 0 n) h where
  anc x y := f.anc (decode hn x) (decode hn y)
  lev x := f.lev (decode hn x)
  refl x _ := f.refl _
  trans _ _ _ _ _ _ := f.trans _ _ _
  chain _ _ _ _ _ _ := f.chain _ _ _
  strict x hx y hy e ne := by
    apply f.strict _ _ e
    intro eq
    exact ne ((enc_dec hn x hx).symm.trans ((congrArg encode eq).trans (enc_dec hn y hy)))
  levels y _ i lt := by
    obtain ⟨x,r,t⟩ := f.levels (decode hn y) i lt
    refine ⟨encode x,encoded x,?_⟩
    rw [dec_enc hn x]
    exact ⟨r,t⟩
  height _ _ := f.height _
  edges _ hx _ hy e := f.edges _ _ (decode_edge hn hx hy e)

theorem productValues (n : ℕ) (hn : 1 ≤ n) :
    graphLinear (pathGraph 2 □ pathGraph n) = U n ∧
    graphDepth (pathGraph 2 □ pathGraph n) = U n := by
  obtain ⟨f⟩ := upper hn 0
  have l : IsLeast {q | GraphColourable (ProductGrid n) q} (U n) :=
    ⟨productColouring hn f, fun _ w ↦ productLower hn w⟩
  have t : IsLeast {h | Nonempty (GraphForest (ProductGrid n) h)} (U n) := by
    refine ⟨⟨f.toGrid hn⟩,?_⟩
    rintro h ⟨g⟩
    exact productLower hn (productColouring hn (fromGrid hn g))
  exact ⟨l.csInf_eq,t.csInf_eq⟩

/-- Original problem on the Mathlib Cartesian product, with both factors explicit. -/
theorem grid_equality (n : ℕ) (hn : 1 ≤ n) :
    graphLinear (pathGraph 2 □ pathGraph n) = graphDepth (pathGraph 2 □ pathGraph n) := by
  obtain ⟨l,t⟩ := productValues n hn
  exact l.trans t.symm

end Ladder
