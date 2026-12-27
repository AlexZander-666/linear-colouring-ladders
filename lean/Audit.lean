import Contract

/-! Public definitions, theorem signatures, and reports of transitive axioms. -/

#print Ladder.V
#check Ladder.V
#print axioms Ladder.V
#print Ladder.band
#check Ladder.band
#print axioms Ladder.band
#check Ladder.inBand
#print axioms Ladder.inBand
#print Ladder.Adj
#check Ladder.Adj
#print axioms Ladder.Adj
#print Ladder.Linear
#check Ladder.Linear
#print axioms Ladder.Linear
#print Ladder.Colourable
#check Ladder.Colourable
#print axioms Ladder.Colourable
#print Ladder.linearNumber
#check Ladder.linearNumber
#print axioms Ladder.linearNumber
#print Ladder.Forest
#check Ladder.Forest
#print axioms Ladder.Forest
#print Ladder.treeDepth
#check Ladder.treeDepth
#print axioms Ladder.treeDepth
#print Ladder.U
#check Ladder.U
#print axioms Ladder.U
#check Ladder.u_one
#print axioms Ladder.u_one
#check Ladder.u_two
#print axioms Ladder.u_two
#check Ladder.u_step
#print axioms Ladder.u_step
#check Ladder.Linear.restrict
#print axioms Ladder.Linear.restrict
#check Ladder.Forest.pathTop
#print axioms Ladder.Forest.pathTop
#check Ladder.Forest.toColourable
#print axioms Ladder.Forest.toColourable
#print Ladder.Route
#check Ladder.Route
#print axioms Ladder.Route
#check Ladder.Route.join
#print axioms Ladder.Route.join
#check Ladder.Route.single
#print axioms Ladder.Route.single
#check Ladder.Route.change
#print axioms Ladder.Route.change
#check Ladder.column
#print axioms Ladder.column
#check Ladder.stepEdge
#print axioms Ladder.stepEdge
#check Ladder.fullRun
#print axioms Ladder.fullRun
#check Ladder.punctured
#print axioms Ladder.punctured
#check Ladder.oneBridge
#print axioms Ladder.oneBridge
#check Ladder.bridge
#print axioms Ladder.bridge
#check Ladder.Linear.onRoute
#print axioms Ladder.Linear.onRoute
#check Ladder.twoSingles
#print axioms Ladder.twoSingles
#check Ladder.traverse
#print axioms Ladder.traverse
#print Ladder.Saves
#check Ladder.Saves
#print axioms Ladder.Saves
#check Ladder.hasOther
#print axioms Ladder.hasOther
#check Ladder.opposite
#print axioms Ladder.opposite
#check Ladder.extraction
#print axioms Ladder.extraction
#check Ladder.reducePalette
#print axioms Ladder.reducePalette
#check Ladder.baseBound
#print axioms Ladder.baseBound
#check Ladder.lower
#print axioms Ladder.lower
#print Ladder.Fits
#check Ladder.Fits
#print axioms Ladder.Fits
#check Ladder.isolated
#print axioms Ladder.isolated
#check Ladder.raiseHeight
#print axioms Ladder.raiseHeight
#check Ladder.graft
#print axioms Ladder.graft
#check Ladder.forestUnion
#print axioms Ladder.forestUnion
#print Ladder.pad
#check Ladder.pad
#print axioms Ladder.pad
#print Ladder.Rows
#check Ladder.Rows
#print axioms Ladder.Rows
#check Ladder.rowsExist
#print axioms Ladder.rowsExist
#check Ladder.Rows.rev
#print axioms Ladder.Rows.rev
#check Ladder.Rows.mirror
#print axioms Ladder.Rows.mirror
#check Ladder.oneColumn
#print axioms Ladder.oneColumn
#check Ladder.twoColumns
#print axioms Ladder.twoColumns
#print Ladder.Supported
#check Ladder.Supported
#print axioms Ladder.Supported
#check Ladder.oddStep
#print axioms Ladder.oddStep
#check Ladder.evenStep
#print axioms Ladder.evenStep
#check Ladder.supported
#print axioms Ladder.supported
#check Ladder.upper
#print axioms Ladder.upper
#print Ladder.ParentForest
#check Ladder.ParentForest
#print axioms Ladder.ParentForest
#print Ladder.parentDepth
#check Ladder.parentDepth
#print axioms Ladder.parentDepth
#print Ladder.Forest.parent
#check Ladder.Forest.parent
#print axioms Ladder.Forest.parent
#check Ladder.Forest.parentUnique
#print axioms Ladder.Forest.parentUnique
#check Ladder.Forest.parentExists
#print axioms Ladder.Forest.parentExists
#check Ladder.Forest.closure
#print axioms Ladder.Forest.closure
#print Ladder.Forest.toParent
#check Ladder.Forest.toParent
#print axioms Ladder.Forest.toParent
#check Ladder.ParentForest.order
#print axioms Ladder.ParentForest.order
#check Ladder.ParentForest.comparable
#print axioms Ladder.ParentForest.comparable
#check Ladder.ParentForest.allLevels
#print axioms Ladder.ParentForest.allLevels
#print Ladder.ParentForest.toAncestor
#check Ladder.ParentForest.toAncestor
#print axioms Ladder.ParentForest.toAncestor
#check Ladder.parent_iff
#print axioms Ladder.parent_iff
#check Ladder.parentDepth_eq
#print axioms Ladder.parentDepth_eq
#check Ladder.optima
#print axioms Ladder.optima
#check Ladder.exactValues
#print axioms Ladder.exactValues
#check Ladder.ladder_equality
#print axioms Ladder.ladder_equality
#check Ladder.ladder_parent_equality
#print axioms Ladder.ladder_parent_equality
#print Ladder.GraphColourable
#check Ladder.GraphColourable
#print axioms Ladder.GraphColourable
#print Ladder.graphLinear
#check Ladder.graphLinear
#print axioms Ladder.graphLinear
#print Ladder.GraphForest
#check Ladder.GraphForest
#print axioms Ladder.GraphForest
#print Ladder.graphDepth
#check Ladder.graphDepth
#print axioms Ladder.graphDepth
#print Ladder.ProductGrid
#check Ladder.ProductGrid
#print axioms Ladder.ProductGrid
#print Ladder.encode
#check Ladder.encode
#print axioms Ladder.encode
#print Ladder.decode
#check Ladder.decode
#print axioms Ladder.decode
#check Ladder.encoded
#print axioms Ladder.encoded
#check Ladder.dec_enc
#print axioms Ladder.dec_enc
#check Ladder.enc_dec
#print axioms Ladder.enc_dec
#check Ladder.encode_inj
#print axioms Ladder.encode_inj
#check Ladder.encode_edge
#print axioms Ladder.encode_edge
#check Ladder.decode_edge
#print axioms Ladder.decode_edge
#check Ladder.transportChain
#print axioms Ladder.transportChain
#check Ladder.productLower
#print axioms Ladder.productLower
#check Ladder.productColouring
#print axioms Ladder.productColouring
#print Ladder.Forest.toGrid
#check Ladder.Forest.toGrid
#print axioms Ladder.Forest.toGrid
#print Ladder.fromGrid
#check Ladder.fromGrid
#print axioms Ladder.fromGrid
#check Ladder.productValues
#print axioms Ladder.productValues
#check Ladder.grid_equality
#print axioms Ladder.grid_equality
#print Ladder.ExactClaim
#check Ladder.ExactClaim
#print axioms Ladder.ExactClaim
#print Ladder.EqualityClaim
#check Ladder.EqualityClaim
#print axioms Ladder.EqualityClaim
