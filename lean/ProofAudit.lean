import Capacity10
import Lean.Util.CollectAxioms

/-!
# Dependency audit
The only purpose of this file is to inspect the already imported proof terms.
No mathematical theorem in Capacity10 imports this file.
-/
open Lean

private def expected : Array Name := #[
  `BlocksBounds,
  `BlocksDecomposition,
  `BlocksLP,
  `BlocksPack,
  `BlocksQueue,
  `BlocksSparse,
  `BooleanExtensions,
  `Capacity10,
  `Dimension,
  `FourChains,
  `LongAllocation,
  `LongAlternative,
  `LongAttain,
  `LongBand,
  `LongBins,
  `LongBudget,
  `LongCLT,
  `LongClipped,
  `LongCone,
  `LongCriterion,
  `LongCritical,
  `LongCriticalBudget,
  `LongCriticalLimit,
  `LongCriticalPacking,
  `LongCriticalUpper,
  `LongDecimal,
  `LongEmbedding,
  `LongError,
  `LongExamples,
  `LongFamily,
  `LongFinal,
  `LongGap,
  `LongGaussian,
  `LongGroups,
  `LongIdentity,
  `LongIntegral,
  `LongInterface,
  `LongInvariant,
  `LongLP,
  `LongLimit,
  `LongLocal,
  `LongLower,
  `LongMaximum,
  `LongMiddle,
  `LongMills,
  `LongMix,
  `LongNormal,
  `LongPacking,
  `LongPlan,
  `LongProduct,
  `LongRectangle,
  `LongRemainder,
  `LongRows,
  `LongSharp,
  `LongSkeleton,
  `LongTailGap,
  `LongTailIntegral,
  `LongTiling,
  `LongTruncation,
  `LongWorst,
  `OrdAmplify,
  `OrdBoundary,
  `OrdBoxes,
  `OrdBoxesGap,
  `OrdBoxesRate,
  `OrdBuild,
  `OrdCentral,
  `OrdClique,
  `OrdCliqueProof,
  `OrdCompress,
  `OrdCorollaries,
  `OrdCriticalSpan,
  `OrdDP,
  `OrdDelta,
  `OrdFill,
  `OrdFull,
  `OrdGlobalMean,
  `OrdGreedy,
  `OrdGrowth,
  `OrdHead,
  `OrdHeight,
  `OrdHeightRange,
  `OrdJoint,
  `OrdLinear,
  `OrdLocalMean,
  `OrdLogs,
  `OrdPath,
  `OrdPotential,
  `OrdPrefix,
  `OrdPromise,
  `OrdRank,
  `OrdSchedule,
  `OrdSearch,
  `OrdSharpRank,
  `OrdSlots,
  `OrdSmallSpan,
  `OrdSpan,
  `OrdSpectrum,
  `OrdStitch,
  `OrdStitchHall,
  `OrdStitchRoute,
  `OrdSuffix,
  `OrdTable,
  `OrdTrim,
  `OrdValues,
  `Prob13,
  `Prob13Layer,
  `Prob13Matching,
  `Prob13Route,
  `Prob13Scale,
  `Prob13Sweep,
  `ProbBase,
  `ProbBirkhoff,
  `ProbEstimate,
  `ProbEstimateBand,
  `ProbEstimateWide,
  `ProbGraph,
  `ProbGroups,
  `ProbHeight,
  `ProbHeightAssign,
  `ProbHeightAxes,
  `ProbHeightBalance,
  `ProbHeightBox,
  `ProbHeightCapacity,
  `ProbHeightChart,
  `ProbHeightCoarse,
  `ProbHeightCut,
  `ProbHeightExample,
  `ProbHeightGap,
  `ProbHeightHall,
  `ProbHeightLarge,
  `ProbHeightLimit,
  `ProbHeightLoad,
  `ProbHeightLocal,
  `ProbHeightRate,
  `ProbHeightScale,
  `ProbHeightTree,
  `ProbHeightUniform,
  `ProbHeightWide,
  `ProbHeightWindow,
  `ProbLast,
  `ProbLocal,
  `ProbMatching,
  `ProbSample,
  `ProbScale,
  `ProbSplit,
  `ProbTail,
  `ProbThin,
  `RankCut,
  `SharpChains,
  `SharpFamily,
  `SharpLP,
  `SharpLoss,
  `SharpMaximum,
  `SharpMiddle,
  `SharpPacking,
  `SharpWallis,
  `TenAssign,
  `TenBoxes,
  `TenBudget,
  `TenC,
  `TenColor,
  `TenCopies,
  `TenCopyLimit,
  `TenCor,
  `TenDP,
  `TenDefect,
  `TenDegrees,
  `TenDiscrete,
  `TenDouble,
  `TenDrift,
  `TenEntropy,
  `TenError,
  `TenExponent,
  `TenFloat,
  `TenGale,
  `TenJump,
  `TenLarge,
  `TenLayer,
  `TenLocal,
  `TenLoss,
  `TenMain,
  `TenMix,
  `TenMoment,
  `TenNormalize,
  `TenOpt,
  `TenPaint,
  `TenRate,
  `TenRealize,
  `TenRoute,
  `TenSharp,
  `TenSlack,
  `TenStarts,
  `TenStitchAPI,
  `TenStrips,
  `TenSweep,
  `TenTracks,
  `TenTwo,
  `TenTwoLP
]

private def depsOf (e : Environment) (names : Array Name) : CollectAxioms.State :=
  (((names.forM CollectAxioms.collect).run e).run {}).2

set_option maxHeartbeats 240000000 in
run_cmd do
  let e ← getEnv
  let mut found : NameSet := {}
  let mut proofs := #[]
  let mut runtime := #[]
  for (m, info) in e.header.moduleNames.zip e.header.moduleData do
    if expected.contains m then
      found := found.insert m
      for ci in info.constants do
        if ci.isTheorem then proofs := proofs.push ci.name
        if ci.isPartial || ci.isUnsafe then runtime := runtime.push ci.name
        if let .axiomInfo _ := ci then
          unless ci.isUnsafe do throwError "Unexpected local axiom {ci.name}"
  for m in expected do
    unless found.contains m do throwError "Missing module {m}"
  let all := depsOf e proofs
  for a in all.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unexpected dependency {a}"
  for helper in runtime do
    if all.visited.contains helper then throwError "Runtime-only helper reached {helper}"
  logInfo m!"Checked {expected.size} source modules and {proofs.size} theorem entries including private helpers"
  logInfo m!"Transitive axioms {all.axioms}"
  let tests : Array (Name × Array Name) := #[

    (`Route.theorem_A, #[`Route.packing,`Route.log_allowance,`TestRounding.matching,`Blocks.float]),
    (`Route.theorem_B, #[`Route.theorem_A,`LongChains.theorem_B_lower,`RankCut.Family.any_band]),
    (`Route.theorem_C, #[`Route.corollary,`LongChains.worst_lower,`LargeBlock.two_sided,`Blocks.dim_colour_simple]),
    (`LongChains.Critical.criterion, #[`Slots.discrete,`Slots.stitch,`Moment.avg_corrected,`Slots.arrange]),
    (`LongChains.Critical.critical_window, #[`Slots.discrete,`LongChains.Critical.row_limits]),
    (`OrdRanks.compute_G, #[`OrdRanks.compressed_G,`OrdRanks.rows_dominate,`OrdRanks.rows_sound]),
    (`OrdRanks.BoxesGap.linear_gap, #[`Boxes.every_skeleton,`Boxes.copy_limit])]
  for (root, need) in tests do
    let some (.thmInfo _) := e.checked.get.find? root | throwError "Not a theorem {root}"
    let dep := depsOf e #[root]
    for name in need do
      unless dep.visited.contains name do throwError "Missing proof dependency {name} in {root}"
    logInfo m!"{root} uses all {need.size} checked dependencies"
