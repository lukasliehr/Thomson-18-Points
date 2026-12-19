import T18.D5MiniFusedProof
import T18.D5MiniVector
import T18.VectorBlocks
import T18.VectorSix
import T18.VectorShared
import T18.Sweep.S4B09
import T18.DirectJobs.TailF4B09
import T18.Sweep.S4B10
import T18.DirectJobs.TailF4B10
import T18.Sweep.S4B11
import T18.DirectJobs.TailF4B11
import T18.Sweep.S4B12
import T18.DirectJobs.TailF4B12
import T18.Sweep.S4B13
import T18.DirectJobs.TailF4B13
import T18.Sweep.S4B14
import T18.DirectJobs.TailF4B14
import T18.Sweep.S4B15
import T18.DirectJobs.TailF4B15

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.FullSix
open Queue
set_option maxRecDepth 65536
set_option maxHeartbeats 75000000
set_option Elab.async false
def idsF4B09 := (((F4B09M2.xs.map position) ++ (F4B09M0.xs.map position)) ++ ((F4B09M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B09.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B09.xs.map Direct.pos))))
theorem coveredF4B09 : Covers F4B09M2.block idsF4B09 := (collect (collect (fast (b := F4B09M2.block) (xs := F4B09M2.xs) Six.unit0) (fast (b := F4B09M0.block) (xs := F4B09M0.xs) Six.unit1)) (collect (fast (b := F4B09M1.block) (xs := F4B09M1.xs) Six.unit2) (collect (share (b := F4B09M2.block) FamilyGroup.KronBatch.S4B09.paid (by decide +kernel)) (direct Direct.TailF4B09.checked))))
theorem markedF4B09 : allMarks F4B09M2.block idsF4B09 = true := by decide +kernel
theorem paidF4B09 : Complete F4B09M2.block := indexed coveredF4B09 markedF4B09

def idsF4B10 := (((F4B10M2.xs.map position) ++ (F4B10M0.xs.map position)) ++ ((FamilyGroup.KronBatch.S4B10.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B10.xs.map Direct.pos)))
theorem coveredF4B10 : Covers F4B10M2.block idsF4B10 := (collect (collect (fast (b := F4B10M2.block) (xs := F4B10M2.xs) Six.unit3) (fast (b := F4B10M0.block) (xs := F4B10M0.xs) Six.unit4)) (collect (share (b := F4B10M2.block) FamilyGroup.KronBatch.S4B10.paid (by decide +kernel)) (direct Direct.TailF4B10.checked)))
theorem markedF4B10 : allMarks F4B10M2.block idsF4B10 = true := by decide +kernel
theorem paidF4B10 : Complete F4B10M2.block := indexed coveredF4B10 markedF4B10

def idsF4B11 := (((F4B11M2.xs.map position) ++ (F4B11M0.xs.map position)) ++ ((F4B11M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B11.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B11.xs.map Direct.pos))))
theorem coveredF4B11 : Covers F4B11M2.block idsF4B11 := (collect (collect (fast (b := F4B11M2.block) (xs := F4B11M2.xs) Six.unit5) (fast (b := F4B11M0.block) (xs := F4B11M0.xs) Six.unit6)) (collect (fast (b := F4B11M1.block) (xs := F4B11M1.xs) Six.unit7) (collect (share (b := F4B11M2.block) FamilyGroup.KronBatch.S4B11.paid (by decide +kernel)) (direct Direct.TailF4B11.checked))))
theorem markedF4B11 : allMarks F4B11M2.block idsF4B11 = true := by decide +kernel
theorem paidF4B11 : Complete F4B11M2.block := indexed coveredF4B11 markedF4B11

def idsF4B12 := (((F4B12M2.xs.map position) ++ (F4B12M0.xs.map position)) ++ ((F4B12M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B12.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B12.xs.map Direct.pos))))
theorem coveredF4B12 : Covers F4B12M2.block idsF4B12 := (collect (collect (fast (b := F4B12M2.block) (xs := F4B12M2.xs) Six.unit8) (fast (b := F4B12M0.block) (xs := F4B12M0.xs) Six.unit9)) (collect (fast (b := F4B12M1.block) (xs := F4B12M1.xs) Six.unit10) (collect (share (b := F4B12M2.block) FamilyGroup.KronBatch.S4B12.paid (by decide +kernel)) (direct Direct.TailF4B12.checked))))
theorem markedF4B12 : allMarks F4B12M2.block idsF4B12 = true := by decide +kernel
theorem paidF4B12 : Complete F4B12M2.block := indexed coveredF4B12 markedF4B12

def idsF4B13 := (((F4B13M2.xs.map position) ++ (F4B13M0.xs.map position)) ++ ((F4B13M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B13.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B13.xs.map Direct.pos))))
theorem coveredF4B13 : Covers F4B13M2.block idsF4B13 := (collect (collect (fast (b := F4B13M2.block) (xs := F4B13M2.xs) Six.unit11) (fast (b := F4B13M0.block) (xs := F4B13M0.xs) Six.unit12)) (collect (fast (b := F4B13M1.block) (xs := F4B13M1.xs) Six.unit13) (collect (share (b := F4B13M2.block) FamilyGroup.KronBatch.S4B13.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B13.checked)))))
theorem markedF4B13 : allMarks F4B13M2.block idsF4B13 = true := by decide +kernel
theorem paidF4B13 : Complete F4B13M2.block := indexed coveredF4B13 markedF4B13

def idsF4B14 := (((F4B14M2.xs.map position) ++ (F4B14M0.xs.map position)) ++ ((F4B14M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B14.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B14.xs.map Direct.pos))))
theorem coveredF4B14 : Covers F4B14M2.block idsF4B14 := (collect (collect (fast (b := F4B14M2.block) (xs := F4B14M2.xs) Six.unit14) (fast (b := F4B14M0.block) (xs := F4B14M0.xs) Six.unit15)) (collect (fast (b := F4B14M1.block) (xs := F4B14M1.xs) Six.unit16) (collect (share (b := F4B14M2.block) FamilyGroup.KronBatch.S4B14.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B14.checked)))))
theorem markedF4B14 : allMarks F4B14M2.block idsF4B14 = true := by decide +kernel
theorem paidF4B14 : Complete F4B14M2.block := indexed coveredF4B14 markedF4B14

def idsF4B15 := (((F4B15M2.xs.map position) ++ (F4B15M0.xs.map position)) ++ ((F4B15M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B15.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B15.xs.map Direct.pos))))
theorem coveredF4B15 : Covers F4B15M2.block idsF4B15 := (collect (collect (fast (b := F4B15M2.block) (xs := F4B15M2.xs) Six.unit17) (fast (b := F4B15M0.block) (xs := F4B15M0.xs) Six.unit18)) (collect (fast (b := F4B15M1.block) (xs := F4B15M1.xs) Six.unit19) (collect (share (b := F4B15M2.block) FamilyGroup.KronBatch.S4B15.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B15.checked)))))
theorem markedF4B15 : allMarks F4B15M2.block idsF4B15 = true := by decide +kernel
theorem paidF4B15 : Complete F4B15M2.block := indexed coveredF4B15 markedF4B15

def blocks := (([F4B09M2.block] ++ ([F4B10M2.block] ++ [F4B11M2.block])) ++ (([F4B12M2.block] ++ [F4B13M2.block]) ++ ([F4B14M2.block] ++ [F4B15M2.block])))
theorem paid : Ready blocks := (join (join (chunk paidF4B09) (join (chunk paidF4B10) (chunk paidF4B11))) (join (join (chunk paidF4B12) (chunk paidF4B13)) (join (chunk paidF4B14) (chunk paidF4B15))))
#print axioms paid
end Thomson18.Whole.Factor.Permute.Vector.FullSix
