import T18.D5MiniFusedProof
import T18.D5MiniVector
import T18.VectorBlocks
import T18.VectorNine
import T18.VectorShared
import T18.Sweep.S5B06
import T18.DirectJobs.TailF5B06
import T18.Sweep.S5B07
import T18.DirectJobs.TailF5B07
import T18.Sweep.S5B08
import T18.DirectJobs.TailF5B08
import T18.Sweep.S5B09
import T18.DirectJobs.TailF5B09
import T18.Sweep.S5B10
import T18.DirectJobs.TailF5B10
import T18.Sweep.S5B11
import T18.DirectJobs.TailF5B11
import T18.Sweep.S5B12
import T18.DirectJobs.TailF5B12

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.FullNine
open Queue
set_option maxRecDepth 65536
set_option maxHeartbeats 75000000
set_option Elab.async false
def idsF5B06 := (((F5B06M2.xs.map position) ++ (F5B06M0.xs.map position)) ++ ((F5B06M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B06.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B06.xs.map Direct.pos))))
theorem coveredF5B06 : Covers F5B06M2.block idsF5B06 := (collect (collect (fast (b := F5B06M2.block) (xs := F5B06M2.xs) Nine.unit0) (fast (b := F5B06M0.block) (xs := F5B06M0.xs) Nine.unit1)) (collect (fast (b := F5B06M1.block) (xs := F5B06M1.xs) Nine.unit2) (collect (share (b := F5B06M2.block) FamilyGroup.KronBatch.S5B06.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B06.checked)))))
theorem markedF5B06 : allMarks F5B06M2.block idsF5B06 = true := by decide +kernel
theorem paidF5B06 : Complete F5B06M2.block := indexed coveredF5B06 markedF5B06

def idsF5B07 := (((F5B07M2.xs.map position) ++ (F5B07M0.xs.map position)) ++ ((F5B07M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B07.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B07.xs.map Direct.pos))))
theorem coveredF5B07 : Covers F5B07M2.block idsF5B07 := (collect (collect (fast (b := F5B07M2.block) (xs := F5B07M2.xs) Nine.unit3) (fast (b := F5B07M0.block) (xs := F5B07M0.xs) Nine.unit4)) (collect (fast (b := F5B07M1.block) (xs := F5B07M1.xs) Nine.unit5) (collect (share (b := F5B07M2.block) FamilyGroup.KronBatch.S5B07.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B07.checked)))))
theorem markedF5B07 : allMarks F5B07M2.block idsF5B07 = true := by decide +kernel
theorem paidF5B07 : Complete F5B07M2.block := indexed coveredF5B07 markedF5B07

def idsF5B08 := (((F5B08M2.xs.map position) ++ (F5B08M0.xs.map position)) ++ ((F5B08M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B08.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B08.xs.map Direct.pos))))
theorem coveredF5B08 : Covers F5B08M2.block idsF5B08 := (collect (collect (fast (b := F5B08M2.block) (xs := F5B08M2.xs) Nine.unit6) (fast (b := F5B08M0.block) (xs := F5B08M0.xs) Nine.unit7)) (collect (fast (b := F5B08M1.block) (xs := F5B08M1.xs) Nine.unit8) (collect (share (b := F5B08M2.block) FamilyGroup.KronBatch.S5B08.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B08.checked)))))
theorem markedF5B08 : allMarks F5B08M2.block idsF5B08 = true := by decide +kernel
theorem paidF5B08 : Complete F5B08M2.block := indexed coveredF5B08 markedF5B08

def idsF5B09 := (((F5B09M2.xs.map position) ++ (F5B09M0.xs.map position)) ++ ((F5B09M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B09.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B09.xs.map Direct.pos))))
theorem coveredF5B09 : Covers F5B09M2.block idsF5B09 := (collect (collect (fast (b := F5B09M2.block) (xs := F5B09M2.xs) Nine.unit9) (fast (b := F5B09M0.block) (xs := F5B09M0.xs) Nine.unit10)) (collect (fast (b := F5B09M1.block) (xs := F5B09M1.xs) Nine.unit11) (collect (share (b := F5B09M2.block) FamilyGroup.KronBatch.S5B09.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B09.checked)))))
theorem markedF5B09 : allMarks F5B09M2.block idsF5B09 = true := by decide +kernel
theorem paidF5B09 : Complete F5B09M2.block := indexed coveredF5B09 markedF5B09

def idsF5B10 := (((F5B10M2.xs.map position) ++ (F5B10M0.xs.map position)) ++ ((F5B10M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B10.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B10.xs.map Direct.pos))))
theorem coveredF5B10 : Covers F5B10M2.block idsF5B10 := (collect (collect (fast (b := F5B10M2.block) (xs := F5B10M2.xs) Nine.unit12) (fast (b := F5B10M0.block) (xs := F5B10M0.xs) Nine.unit13)) (collect (fast (b := F5B10M1.block) (xs := F5B10M1.xs) Nine.unit14) (collect (share (b := F5B10M2.block) FamilyGroup.KronBatch.S5B10.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B10.checked)))))
theorem markedF5B10 : allMarks F5B10M2.block idsF5B10 = true := by decide +kernel
theorem paidF5B10 : Complete F5B10M2.block := indexed coveredF5B10 markedF5B10

def idsF5B11 := (((F5B11M2.xs.map position) ++ (F5B11M0.xs.map position)) ++ ((F5B11M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B11.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B11.xs.map Direct.pos))))
theorem coveredF5B11 : Covers F5B11M2.block idsF5B11 := (collect (collect (fast (b := F5B11M2.block) (xs := F5B11M2.xs) Nine.unit15) (fast (b := F5B11M0.block) (xs := F5B11M0.xs) Nine.unit16)) (collect (fast (b := F5B11M1.block) (xs := F5B11M1.xs) Nine.unit17) (collect (share (b := F5B11M2.block) FamilyGroup.KronBatch.S5B11.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B11.checked)))))
theorem markedF5B11 : allMarks F5B11M2.block idsF5B11 = true := by decide +kernel
theorem paidF5B11 : Complete F5B11M2.block := indexed coveredF5B11 markedF5B11

def idsF5B12 := (((F5B12M2.xs.map position) ++ (F5B12M0.xs.map position)) ++ ((F5B12M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B12.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B12.xs.map Direct.pos))))
theorem coveredF5B12 : Covers F5B12M2.block idsF5B12 := (collect (collect (fast (b := F5B12M2.block) (xs := F5B12M2.xs) Nine.unit18) (fast (b := F5B12M0.block) (xs := F5B12M0.xs) Nine.unit19)) (collect (fast (b := F5B12M1.block) (xs := F5B12M1.xs) Nine.unit20) (collect (share (b := F5B12M2.block) FamilyGroup.KronBatch.S5B12.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B12.checked)))))
theorem markedF5B12 : allMarks F5B12M2.block idsF5B12 = true := by decide +kernel
theorem paidF5B12 : Complete F5B12M2.block := indexed coveredF5B12 markedF5B12

def blocks := (([F5B06M2.block] ++ ([F5B07M2.block] ++ [F5B08M2.block])) ++ (([F5B09M2.block] ++ [F5B10M2.block]) ++ ([F5B11M2.block] ++ [F5B12M2.block])))
theorem paid : Ready blocks := (join (join (chunk paidF5B06) (join (chunk paidF5B07) (chunk paidF5B08))) (join (join (chunk paidF5B09) (chunk paidF5B10)) (join (chunk paidF5B11) (chunk paidF5B12))))
#print axioms paid
end Thomson18.Whole.Factor.Permute.Vector.FullNine
