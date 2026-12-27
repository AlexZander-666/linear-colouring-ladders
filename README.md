# Linear colouring and treedepth of ladders

Bowen Zuo and Xiaojuan Luo (corresponding author)  
East China University of Science and Technology

For every positive integer n the linear chromatic number and treedepth of the Cartesian product of the paths on 2 and n vertices coincide. Their common value satisfies U(1) = 2, U(2) = 3 and U(n) = 2 + U(floor((n − 1)/2)) for n ≥ 3. This treats [Question 1](https://arxiv.org/abs/2612.31388v1) for two rows. Wider rectangles remain outside the claim.

Read the [paper](paper/ladder.pdf) or its [TeX source](paper/ladder.tex). The key observation is that if neither end loses two colours, every colour on a path joining the punctured ends occurs on both ends. The upper bound keeps a possible extra leaf at each end. The paper gives the attribution for the Hamiltonian argument and prior ranking results.

## Reproduce the proof

Use Linux, Git, Python 3.10 or newer and Lean 4.33.1. The project pins Mathlib and its dependencies in [lake-manifest.json](lean/lake-manifest.json). Run inside the lean directory. With a fresh checkout, use the pinned toolchain to prepare dependencies with the following commands. The first step needs network access.

    cd lean
    lake exe cache get
    python3 -IB replay.py check01

Alternatively, with an existing compatible package cache, set LADDER_PACKAGES to the absolute path of the prepared packages directory containing mathlib and the other eight Git checkouts. Set LADDER_LEAN_ROOT if the Lean installation is outside the standard elan toolchain directory. Run the Python command above with a new output directory name each time. To compile the paper, run pdflatex twice on ladder.tex from its directory.

The script verifies Git revisions and checks for tracked Lean source differences. It uses prebuilt dependencies, compiles all local modules in order with one thread, compares the complete type and axiom transcript with [expected.log](lean/expected.log), and replays each local module with the toolchain's leanchecker. It saves the output in the new directory. The original proof does not depend on external numerical certificates. Dependency caches and the Lean implementation form part of the trusted environment.

## Match the statement to the proof

* [LadderGrid](lean/LadderGrid.lean) defines GraphColourable, GraphForest and the minima on Mathlib graphs. Ladder.productValues identifies both minima, and Ladder.grid_equality states their equality. [Contract](lean/Contract.lean) assigns both directly to the positive-width statements.
* [LadderBase](lean/LadderBase.lean) defines the recurrence, paths and covering forests. [LadderParent](lean/LadderParent.lean) verifies the parent relation. Encoding and decoding in LadderGrid preserve adjacency on the band.
* [LadderPath](lean/LadderPath.lean) constructs the punctured paths. [LadderLower](lean/LadderLower.lean) proves two labels can be removed from one end's palette, using a single colouring. [LadderForest](lean/LadderForest.lean) and [LadderUpper](lean/LadderUpper.lean) build the covering forests. [Ladder](lean/Ladder.lean) combines the bounds. [Audit](lean/Audit.lean) queries the definitions, types and transitive axioms.

## Rights and contributions

The original code under lean is distributed under the [Apache License 2.0](LICENSE). The authors retain copyright in the paper, which is separate from the code licence. Dependency licences remain with their respective projects. Bowen Zuo provided the ideas, decisions and methods. Xiaojuan Luo oversaw the research direction. AI assisted with writing the proof exposition, code and verification checks.
