import T18.FamilyPilotSet
import T18.CohortBatch
import T18.FamilyMembers
import T18.FactorTinyCatalog
import T18.OrderedSpanInputs
import T18.SpanChecks
import T18.PermTrialP00
import T18.PermTrialP01
import T18.PermTrialP02

/-! Original census positions from the earlier sparse exclusions.
Each slice stores the original block and its list of positions. A
matching packed graph word transports the graph at every position.
Completeness is tested separately by the block marker equation. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Prior.Catalog
open FamilyGroup
set_option Elab.async false

structure Slice where
  b : Block
  ids : List Nat

noncomputable def takeFor (b : Block) (s : Slice) :=
  if Nat.beq b.graphs s.b.graphs then s.ids else []

noncomputable def fromRecord (r : Record) : Slice := ⟨r.block,r.indices⟩
noncomputable def families :=
  (Pilot.records ++ KronBatch.Cohort.records).map fromRecord

noncomputable def fromBatch (a : Tiny.Ordinary.Batch) : Slice :=
  ⟨a.b,a.rs.map Tiny.Ordinary.ordinal⟩
noncomputable def trits :=
  (Tiny.Ordinary.batches ++ Tiny.Hold.batches).map fromBatch

noncomputable def fromSample : Tiny.SpanSample.Input → Slice
  | .trit b r => ⟨b,[Tiny.Ordinary.ordinal r]⟩
  | .direct b r => ⟨b,[Direct.pos r]⟩
  | .p00 b r | .p01 b r | .p02 b r => ⟨b,[position r]⟩
noncomputable def calibration := Tiny.SpanSample.samples.map fromSample

noncomputable def early : List (Block × Nat) :=
  [(blocks1.getD 0 ⟨0,0,0⟩,21), (Tiny.Sample.block0,1451),
   (Tiny.Sample.block1,1978), (Tiny.Sample.block2,1626), (Tiny.Sample.block3,0),
   (Tiny.Sample.block4,1430), (Tiny.Sample.block5,358),
   (Tiny.Sample.block6,1779), (Tiny.Sample.block7,0)]

noncomputable def single (a : Block × Nat) : Slice := ⟨a.1,[a.2]⟩

noncomputable def switchedSlice (b : Block) (xs : List Nat) : Slice :=
  ⟨b,xs.map Permute.pos⟩
noncomputable def permutations :=
  [switchedSlice P00.block P00.xs, switchedSlice P01.block P01.xs,
    switchedSlice P02.block P02.xs]

noncomputable def baseFamily : Slice := ⟨FamilyCheck.block,FamilyCheck.indices⟩

noncomputable def all :=
  families ++ (trits ++ (calibration ++ (early.map single ++ (permutations ++ [baseFamily]))))

noncomputable def slots (b : Block) := all.flatMap (takeFor b)

end Thomson18.Whole.Factor.Permute.Vector.Prior.Catalog
