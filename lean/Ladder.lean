import LadderLower
import LadderUpper
import LadderParent

/-!
# The linear chromatic number and treedepth of two-row ladders agree

The two minima are attained. The theorem applies at every positive length, and neither
a ranking formula nor a table of finite cases is imported.
-/

namespace Ladder

/-- Common optimum, formulated without relying on a default value for an empty infimum. -/
theorem optima {n : ℕ} (hn : 0 < n) (a : ℕ) :
    IsLeast {q | Colourable (band a n) q} (U n) ∧
    IsLeast {h | Nonempty (Forest (band a n) h)} (U n) := by
  have lo : ∀ q, Colourable (band a n) q → U n ≤ q := by
    rintro q ⟨c,S,lin,uses,size⟩
    exact le_trans (lower hn a c S lin uses) size
  obtain ⟨f⟩ := upper hn a
  refine ⟨⟨f.toColourable,fun q h ↦ lo q h⟩,⟨⟨f⟩,?_⟩⟩
  rintro h ⟨g⟩
  exact lo h g.toColourable

/-- The explicit recurrence is attained on both sides, for every translated ladder. -/
theorem exactValues {n : ℕ} (hn : 0 < n) (a : ℕ) :
    linearNumber (band a n) = U n ∧ treeDepth (band a n) = U n ∧
    parentDepth (band a n) = U n := by
  obtain ⟨l,t⟩ := optima hn a
  exact ⟨l.csInf_eq,t.csInf_eq,(parentDepth_eq _).trans t.csInf_eq⟩

/-- The requested equality, with columns 0 through n-1. -/
theorem ladder_equality (n : ℕ) (hn : 1 ≤ n) :
    linearNumber (band 0 n) = treeDepth (band 0 n) := by
  obtain ⟨l,t,_⟩ := exactValues hn 0
  exact l.trans t.symm

/-- The same equality using the reflexive transitive closure of actual parent edges. -/
theorem ladder_parent_equality (n : ℕ) (hn : 1 ≤ n) :
    linearNumber (band 0 n) = parentDepth (band 0 n) := by
  rw [parentDepth_eq,ladder_equality n hn]

end Ladder
