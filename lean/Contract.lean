import LadderGrid

open SimpleGraph

namespace Ladder

def ExactClaim : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    graphLinear (pathGraph 2 □ pathGraph n) = U n ∧
    graphDepth (pathGraph 2 □ pathGraph n) = U n

def EqualityClaim : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    graphLinear (pathGraph 2 □ pathGraph n) = graphDepth (pathGraph 2 □ pathGraph n)

example : ExactClaim := productValues
example : EqualityClaim := grid_equality

end Ladder
