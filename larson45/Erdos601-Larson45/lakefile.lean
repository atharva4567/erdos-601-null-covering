import Lake
open Lake DSL

package «erdos601-audit» where
  leanOptions := #[⟨`warningAsError, true⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib Erdos601Proof where
  roots := #[`Erdos601RankConcentration, `Erdos601Graph, `Erdos601NullCovering, `Erdos601OmissionProtection, `Erdos601ParallelAntichains, `Erdos601OrdinalCoverDescent, `Erdos601Larson45]

lean_lib Erdos601Research where
  roots := #[`Erdos601Adaptive, `Erdos601AncestorPackets, `Erdos601BlockQuotient, `Erdos601BranchEscape, `Erdos601CappedRealization, `Erdos601CapTransfer, `Erdos601Category, `Erdos601CenteredCover, `Erdos601ClosureExponent, `Erdos601CofiniteCover, `Erdos601CohenOverlap, `Erdos601CohenProduct, `Erdos601CohenRows, `Erdos601ColumnSplitting, `Erdos601Countable, `Erdos601CoverArity, `Erdos601CoverBlocks, `Erdos601CoverCompression, `Erdos601CoverProjections, `Erdos601CoverQuotients, `Erdos601CoverRanks, `Erdos601CumulativeProtection, `Erdos601Decisions, `Erdos601DescendantRank, `Erdos601FiniteCoverModel, `Erdos601FiniteSetMappings, `Erdos601FirstExit, `Erdos601Fusion, `Erdos601Gluing, `Erdos601GuardedHistories, `Erdos601GuardedRepair, `Erdos601Guessing, `Erdos601HigherThreshold, `Erdos601Histories, `Erdos601KernelCones, `Erdos601KernelTags, `Erdos601LabelSeparation, `Erdos601LinkedMenus, `Erdos601OrdinalReencoding, `Erdos601Patterns, `Erdos601Pinning, `Erdos601Projections, `Erdos601Protected, `Erdos601Reservations, `Erdos601ReverseProduct, `Erdos601RoutedRepair, `Erdos601RowColoring, `Erdos601RowContacts, `Erdos601Selectors, `Erdos601Signatures, `Erdos601SingularBatches, `Erdos601StationaryColors, `Erdos601StrategicFusion, `Erdos601Stretch, `Erdos601SuslinAudit, `Erdos601SymmetricGlue, `Erdos601SymmetricPrediction, `Erdos601TerminalVersions, `Erdos601Theorem, `Erdos601TouchedColumn, `Erdos601TreeKernel, `Erdos601Uniformization, `Erdos601UpstreamBridge, `Erdos601VertexCover, `Erdos601VertexSlices, `Erdos601WideColumns]
