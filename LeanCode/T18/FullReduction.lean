import T18.DeleteAll
import T18.VectorFinal
import T18.GraphBoundsMarkedFinal
import T18.GraphBoundsMarkedTreeOnly
import T18.MarkedR14
import T18.MarkedR15
import T18.MarkedR16
import T18.MarkedR17
import T18.MarkedR18
import T18.HistogramComplete
import T18.GraphBoundsMarkedUnary
import T18.FrontierPaid175
import T18.OrderedReceipts.Part077
import T18.VectorBalanced
import T18.MarkedR12
import T18.MarkedR13
import T18.FrontierDense
import T18.FrontierPaid17
import T18.DeleteCover21504
import T18.MarkedSpecialPartial
import T18.Prior067Ready
import T18.OrderedReceipts.Part074
import T18.VectorProgressEleven
import T18.VectorProgressTen
import T18.VectorProgressNine
import T18.MarkedOrdinaryNumeric
import T18.MarkedR09
import T18.MarkedR10
import T18.MarkedR11
import T18.HistogramNumeric72
import T18.HistogramStage72
import T18.DeleteCover16384
import T18.GraphBoundsMarkedExact
import T18.VectorProgressEight
import T18.VectorProgressSeven
import T18.MarkedR06
import T18.MarkedR07
import T18.HistogramStage52
import T18.DeleteCover8192
import T18.GraphBoundsMarkedCuts
import T18.OrderedReceipts.B074K3
import T18.VectorOrdinary
import T18.VectorProgressSix
import T18.VectorProgressSubset
import T18.VectorProgressFifth
import T18.VectorProgressFourth
import T18.MarkedR03
import T18.MarkedR05
import T18.HistogramStage12
import T18.MarkedR02
import T18.FrontierPrefix
import T18.VectorHold
import T18.VectorProgressThird
import T18.VectorPlus
import T18.MarkedR00
import T18.MarkedR01
import T18.MarkedPartial
import T18.HistogramStage02
import T18.StrongComplete
import T18.HistogramStage61
import T18.DrawingEmbedThrough16
import T18.DrawingCountFull
import T18.FrontierForest
import T18.VectorProgress
import T18.VectorUnion
import T18.VectorBlocks
import T18.MarkedBoxTransfer
import T18.FrontierStrip
import T18.HistogramStage41
import T18.StrongJoined43
import T18.OrderedClosed
import T18.DrawingCountProofhvm2
import T18.HistogramStage51
import T18.SweptDirect
import T18.HistogramOrdered
import T18.FrontierRefine
import T18.DrawingEmbedThrough15
import T18.OrderedAllSmall12
import T18.StrongJoined38
import T18.DrawingEmbedThrough14
import T18.SweepProof
import T18.HistogramSamples
import T18.LabelledAll
import T18.DrawingCountProofhv2
import T18.FrontierAdvance
import T18.OrderedAllSmall07
import T18.StrongJoined31
import T18.LabelledDeletionBoxPairs
import T18.OrderedAllSmall05
import T18.OrderedAllSmall04
import T18.StrongJoined20
import T18.FrontierReady
import T18.CohortRoutes
import T18.HistogramThreeFree
import T18.LeafJoined184Sound
import T18.DrawingCountPair
import T18.OrderedAllSmall01
import T18.DrawingEmbedThrough12
import T18.CountFinish
import T18.StrongJoined11
import T18.OrderedAllThirteen
import T18.DrawingEmbedMasks
import T18.FamilyBlockProof
import T18.HistogramAll
import T18.DrawingCountFour
import T18.LabelledSoloCPairs
import T18.LeafJoined80Sound
import T18.OrderedAllTen
import T18.FamilyParallel
import T18.StrongJoined03
import T18.DrawingEmbedDebtWalk
import T18.DrawingCountHalf
import T18.FamilyRoutes
import T18.LabelledFlipBoxPairs
import T18.OrbitPlans
import T18.LeafLiteDemo
import T18.HistogramPilot
import T18.OrderedAllFive
import T18.DrawingEmbedRoutes
import T18.DrawingCountThree
import T18.MarkedCellFolded
import T18.OrderedAllFour
import T18.OrderedAllTwo
import T18.OrderedAllOne
import T18.HistogramChecked
import T18.MarkedCellPolynomial
import T18.DrawingEmbedBatches
import T18.LeafOrdinary
import T18.OrderedReplacements
import T18.DrawingCountRadial
import T18.Histogram
import T18.PricePrefix
import T18.LabelledSoloBPairs
import T18.LabelledSoloAPairs
import T18.MarkedCellCoverage
import T18.GraphBoundsValence
import T18.LeafDispatch
import T18.GlobalStaged
import T18.DrawingCountAssembly
import T18.DrawingEmbed
import T18.ShortCover
import T18.FactorSolution
import T18.Anchors
import T18.MapCover
import T18.AnchorsConversion
import T18.AnchorsFreeClosed
import T18.PriceCost
import T18.GraphBoundsBills
import T18.WholeArchive
import T18.GlobalWhole
import T18.TreeNumeric
import T18.CompactCover
import T18.OrderedPilot
import T18.LabelledNumbers
import T18.GraphBoundsC04
import T18.MarkedC03

/-! Outstanding inputs of the global verification. The stage proofs
below operate on the actual whole-graph and tree data. -/
noncomputable section
namespace Thomson18
open Queue Whole
open scoped RealInnerProductSpace Classical

namespace Generation.Resume
open Deletion

def Through8192 : Prop :=
  Open census ∨ ∃ tail : List Graph,
    Priority.Sparse.Tail (Forest.Front8192.keys ++ tail) ∧
    Refine.Walks census (Funded.Ordered.remaining tail)

theorem through8192 (h : Through8192) : Cover.Traversal census := by
  rcases h with old | ⟨tail, gen, rest⟩
  · exact assemble old
  · exact Images.Complete8192.traversal (tail := tail) (Priority.Sparse.generate gen) rest

end Generation.Resume

namespace Generation.Resume
open Deletion

def Through16384 : Prop :=
  Through8192 ∨ ∃ tail : List Graph,
    Priority.Sparse.Tail (Forest.Front16384.keys ++ tail) ∧
    Refine.Walks census (Funded.Ordered.remaining tail)

theorem through16384 (h : Through16384) : Cover.Traversal census := by
  rcases h with old | ⟨tail, gen, rest⟩
  · exact through8192 old
  · exact Images.Complete16384.traversal (tail := tail) (Priority.Sparse.generate gen) rest

end Generation.Resume

namespace Generation.Resume
open Deletion

def Through21504 : Prop :=
  Through16384 ∨ ∃ tail : List Graph,
    Priority.Sparse.Tail (Forest.Front21504.keys ++ tail) ∧
    Refine.Walks census (Funded.Ordered.remaining tail)

theorem through21504 (h : Through21504) : Cover.Traversal census := by
  rcases h with old | ⟨tail, gen, rest⟩
  · exact through16384 old
  · exact Images.Complete21504.traversal (tail := tail) (Priority.Sparse.generate gen) rest

end Generation.Resume

structure Pending : Prop where

namespace Pending

theorem labelled : Labelled.LocalIdentities :=
  Labelled.local_identities

theorem conditions (h : Pending) (X : Configuration) (hx : Competitive X) :
    Cover.Constraints X :=
  let hU := hx.2.2.trans (show U ≤ 120.08446745 by norm_num [U])
  let ⟨cap,central⟩ := Anchors.C02 hx.1 hx.2.1 hU
  let a := Thomson18.Marked.Poly.sign_tests
    (Thomson18.Marked.Cell.ordinaryChecks (Thomson18.Marked.Box12.Numeric.finish (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R00.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R01.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R02.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R03.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R05.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R06.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R07.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R09.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R10.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R11.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R12.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R13.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R14.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R15.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R16.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R17.signed (Thomson18.Marked.Cell.record Thomson18.Marked.Box12.R18.signed Thomson18.Marked.Cell.initial))))))))))))))))) (by decide +kernel)))
    (Thomson18.Marked.Cell.foldedChecks Thomson18.Marked.Special.Exterior.allFolded)
  have m : Queue.Marked X :=
    ⟨cap, Thomson18.Marked.zero_gap a hx.1 hx.2.1 hx.2.2 cap central,
      Thomson18.Marked.one_gap a hx.1 hx.2.1 hx.2.2 cap⟩
  ⟨m, Crossing.mixed_test hx cap,
    Crossing.Star.valence hx cap,
    Histogram.trial Histogram.Complete.checks hx.1 hx.2.1 (fun i j he => (cap i j he).trans (by norm_num))
      (DrawingCounts.valid_degrees (Crossing.Star.valence hx cap).poles hx.2.2)⟩

theorem counts (h : Pending) (X : Configuration) (hx : Competitive X) :
    Cover.Affine X :=
  DrawingCounts.Triple.affine DrawingCounts.Triple.proved hx fun i j he =>
    ((h.conditions X hx).separated.cap i j he).trans (by norm_num)

theorem domains (h : Pending) : DomainConditions :=
  fun X hx =>
    let hc := h.conditions X hx
    hc.separated.geometric hx.1 hc.mixed hx.2.2

theorem graph_cover (h : Pending) : Cover.Traversal census :=
  Deletion.Images.Final.traversal

theorem root_cover (h : Pending) : QueueCover :=
  Whole.to_queue dispatch
    (Cover.maps_via_embedding h.graph_cover h.counts h.conditions)
    ⟨Cover.price_routes PriceCore.complete h.conditions,
     Whole.Factor.Permute.Vector.Final.five h.conditions,
     FactorReplay.six h.domains⟩
    (Faster.first_cut h.domains Leaf.Lite.Joined184.allPrices)

theorem localization (h : Pending) : Localization :=
  localization_of_queue h.domains h.root_cover
    StrongPrice.Joined45.all_checked
    Ordered.closed_transport
    Labelled.final_verified

#print axioms root_cover
#print axioms localization
end Pending
end Thomson18
