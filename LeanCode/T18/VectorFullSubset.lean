import T18.VectorBlocks
import T18.VectorSubset
import T18.VectorShared
import T18.Sweep.S4B08
import T18.DirectJobs.TailF4B08
import T18.Sweep.S4B16
import T18.DirectJobs.TailF4B16
import T18.Sweep.S5B05
import T18.DirectJobs.TailF5B05

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.FullSubset
open Queue
set_option maxRecDepth 65536
set_option maxHeartbeats 75000000
set_option Elab.async false
def idsF4B08 := (((F4B08M2.xs.map position) ++ (F4B08M0.xs.map position)) ++ ((F4B08M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B08.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B08.xs.map Direct.pos))))
theorem coveredF4B08 : Covers F4B08M2.block idsF4B08 := (collect (collect (fast (b := F4B08M2.block) (xs := F4B08M2.xs) Subset.unit0) (fast (b := F4B08M0.block) (xs := F4B08M0.xs) Subset.unit1)) (collect (fast (b := F4B08M1.block) (xs := F4B08M1.xs) Subset.unit2) (collect (share (b := F4B08M2.block) FamilyGroup.KronBatch.S4B08.paid (by decide +kernel)) (direct Direct.TailF4B08.checked))))
theorem markedF4B08 : allMarks F4B08M2.block idsF4B08 = true := by decide +kernel
theorem paidF4B08 : Complete F4B08M2.block := indexed coveredF4B08 markedF4B08

def idsF4B16 := (((F4B16M2.xs.map position) ++ (F4B16M0.xs.map position)) ++ ((F4B16M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B16.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B16.xs.map Direct.pos))))
theorem coveredF4B16 : Covers F4B16M2.block idsF4B16 := (collect (collect (fast (b := F4B16M2.block) (xs := F4B16M2.xs) Subset.unit3) (fast (b := F4B16M0.block) (xs := F4B16M0.xs) Subset.unit4)) (collect (fast (b := F4B16M1.block) (xs := F4B16M1.xs) Subset.unit5) (collect (share (b := F4B16M2.block) FamilyGroup.KronBatch.S4B16.paid (by decide +kernel)) (direct Direct.TailF4B16.checked))))
theorem markedF4B16 : allMarks F4B16M2.block idsF4B16 = true := by decide +kernel
theorem paidF4B16 : Complete F4B16M2.block := indexed coveredF4B16 markedF4B16

def idsF5B05 := (((F5B05M2.xs.map position) ++ (F5B05M0.xs.map position)) ++ ((F5B05M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B05.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B05.xs.map Direct.pos))))
theorem coveredF5B05 : Covers F5B05M2.block idsF5B05 := (collect (collect (fast (b := F5B05M2.block) (xs := F5B05M2.xs) Subset.unit6) (fast (b := F5B05M0.block) (xs := F5B05M0.xs) Subset.unit7)) (collect (fast (b := F5B05M1.block) (xs := F5B05M1.xs) Subset.unit8) (collect (share (b := F5B05M2.block) FamilyGroup.KronBatch.S5B05.paid (by decide +kernel)) (direct Direct.TailF5B05.checked))))
theorem markedF5B05 : allMarks F5B05M2.block idsF5B05 = true := by decide +kernel
theorem paidF5B05 : Complete F5B05M2.block := indexed coveredF5B05 markedF5B05

def blocks := ([F4B08M2.block] ++ ([F4B16M2.block] ++ [F5B05M2.block]))
theorem paid : Ready blocks := (join (chunk paidF4B08) (join (chunk paidF4B16) (chunk paidF5B05)))
#print axioms paid
end Thomson18.Whole.Factor.Permute.Vector.FullSubset
