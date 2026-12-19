import T18.D5MiniFusedProof
import T18.D5MiniVector
import T18.VectorBlocks
import T18.VectorSeven
import T18.VectorShared
import T18.Sweep.S4B17
import T18.DirectJobs.TailF4B17
import T18.Sweep.S4B18
import T18.DirectJobs.TailF4B18
import T18.Sweep.S4B19
import T18.DirectJobs.TailF4B19
import T18.Sweep.S4B20
import T18.DirectJobs.TailF4B20
import T18.Sweep.S4B21
import T18.DirectJobs.TailF4B21
import T18.Sweep.S4B22
import T18.DirectJobs.TailF4B22
import T18.Sweep.S4B23
import T18.DirectJobs.TailF4B23
import T18.Sweep.S4B24
import T18.DirectJobs.TailF4B24
import T18.Sweep.S4B25
import T18.DirectJobs.TailF4B25

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.FullSeven
open Queue
set_option maxRecDepth 65536
set_option maxHeartbeats 75000000
set_option Elab.async false
def idsF4B17 := (((F4B17M2.xs.map position) ++ (F4B17M0.xs.map position)) ++ ((F4B17M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B17.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B17.xs.map Direct.pos))))
theorem coveredF4B17 : Covers F4B17M2.block idsF4B17 := (collect (collect (fast (b := F4B17M2.block) (xs := F4B17M2.xs) Seven.unit0) (fast (b := F4B17M0.block) (xs := F4B17M0.xs) Seven.unit1)) (collect (fast (b := F4B17M1.block) (xs := F4B17M1.xs) Seven.unit2) (collect (share (b := F4B17M2.block) FamilyGroup.KronBatch.S4B17.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B17.checked)))))
theorem markedF4B17 : allMarks F4B17M2.block idsF4B17 = true := by decide +kernel
theorem paidF4B17 : Complete F4B17M2.block := indexed coveredF4B17 markedF4B17

def idsF4B18 := (((F4B18M2.xs.map position) ++ (F4B18M0.xs.map position)) ++ ((F4B18M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B18.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B18.xs.map Direct.pos))))
theorem coveredF4B18 : Covers F4B18M2.block idsF4B18 := (collect (collect (fast (b := F4B18M2.block) (xs := F4B18M2.xs) Seven.unit3) (fast (b := F4B18M0.block) (xs := F4B18M0.xs) Seven.unit4)) (collect (fast (b := F4B18M1.block) (xs := F4B18M1.xs) Seven.unit5) (collect (share (b := F4B18M2.block) FamilyGroup.KronBatch.S4B18.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B18.checked)))))
theorem markedF4B18 : allMarks F4B18M2.block idsF4B18 = true := by decide +kernel
theorem paidF4B18 : Complete F4B18M2.block := indexed coveredF4B18 markedF4B18

def idsF4B19 := (((F4B19M2.xs.map position) ++ (F4B19M0.xs.map position)) ++ ((F4B19M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B19.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B19.xs.map Direct.pos))))
theorem coveredF4B19 : Covers F4B19M2.block idsF4B19 := (collect (collect (fast (b := F4B19M2.block) (xs := F4B19M2.xs) Seven.unit6) (fast (b := F4B19M0.block) (xs := F4B19M0.xs) Seven.unit7)) (collect (fast (b := F4B19M1.block) (xs := F4B19M1.xs) Seven.unit8) (collect (share (b := F4B19M2.block) FamilyGroup.KronBatch.S4B19.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B19.checked)))))
theorem markedF4B19 : allMarks F4B19M2.block idsF4B19 = true := by decide +kernel
theorem paidF4B19 : Complete F4B19M2.block := indexed coveredF4B19 markedF4B19

def idsF4B20 := (((F4B20M2.xs.map position) ++ (F4B20M0.xs.map position)) ++ ((F4B20M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B20.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B20.xs.map Direct.pos))))
theorem coveredF4B20 : Covers F4B20M2.block idsF4B20 := (collect (collect (fast (b := F4B20M2.block) (xs := F4B20M2.xs) Seven.unit9) (fast (b := F4B20M0.block) (xs := F4B20M0.xs) Seven.unit10)) (collect (fast (b := F4B20M1.block) (xs := F4B20M1.xs) Seven.unit11) (collect (share (b := F4B20M2.block) FamilyGroup.KronBatch.S4B20.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B20.checked)))))
theorem markedF4B20 : allMarks F4B20M2.block idsF4B20 = true := by decide +kernel
theorem paidF4B20 : Complete F4B20M2.block := indexed coveredF4B20 markedF4B20

def idsF4B21 := (((F4B21M2.xs.map position) ++ (F4B21M0.xs.map position)) ++ ((F4B21M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B21.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B21.xs.map Direct.pos))))
theorem coveredF4B21 : Covers F4B21M2.block idsF4B21 := (collect (collect (fast (b := F4B21M2.block) (xs := F4B21M2.xs) Seven.unit12) (fast (b := F4B21M0.block) (xs := F4B21M0.xs) Seven.unit13)) (collect (fast (b := F4B21M1.block) (xs := F4B21M1.xs) Seven.unit14) (collect (share (b := F4B21M2.block) FamilyGroup.KronBatch.S4B21.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B21.checked)))))
theorem markedF4B21 : allMarks F4B21M2.block idsF4B21 = true := by decide +kernel
theorem paidF4B21 : Complete F4B21M2.block := indexed coveredF4B21 markedF4B21

def idsF4B22 := (((F4B22M2.xs.map position) ++ (F4B22M0.xs.map position)) ++ ((F4B22M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B22.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B22.xs.map Direct.pos))))
theorem coveredF4B22 : Covers F4B22M2.block idsF4B22 := (collect (collect (fast (b := F4B22M2.block) (xs := F4B22M2.xs) Seven.unit15) (fast (b := F4B22M0.block) (xs := F4B22M0.xs) Seven.unit16)) (collect (fast (b := F4B22M1.block) (xs := F4B22M1.xs) Seven.unit17) (collect (share (b := F4B22M2.block) FamilyGroup.KronBatch.S4B22.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B22.checked)))))
theorem markedF4B22 : allMarks F4B22M2.block idsF4B22 = true := by decide +kernel
theorem paidF4B22 : Complete F4B22M2.block := indexed coveredF4B22 markedF4B22

def idsF4B23 := (((F4B23M2.xs.map position) ++ (F4B23M0.xs.map position)) ++ ((F4B23M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B23.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B23.xs.map Direct.pos))))
theorem coveredF4B23 : Covers F4B23M2.block idsF4B23 := (collect (collect (fast (b := F4B23M2.block) (xs := F4B23M2.xs) Seven.unit18) (fast (b := F4B23M0.block) (xs := F4B23M0.xs) Seven.unit19)) (collect (fast (b := F4B23M1.block) (xs := F4B23M1.xs) Seven.unit20) (collect (share (b := F4B23M2.block) FamilyGroup.KronBatch.S4B23.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B23.checked)))))
theorem markedF4B23 : allMarks F4B23M2.block idsF4B23 = true := by decide +kernel
theorem paidF4B23 : Complete F4B23M2.block := indexed coveredF4B23 markedF4B23

def idsF4B24 := (((F4B24M2.xs.map position) ++ (F4B24M0.xs.map position)) ++ ((F4B24M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B24.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B24.xs.map Direct.pos))))
theorem coveredF4B24 : Covers F4B24M2.block idsF4B24 := (collect (collect (fast (b := F4B24M2.block) (xs := F4B24M2.xs) Seven.unit21) (fast (b := F4B24M0.block) (xs := F4B24M0.xs) Seven.unit22)) (collect (fast (b := F4B24M1.block) (xs := F4B24M1.xs) Seven.unit23) (collect (share (b := F4B24M2.block) FamilyGroup.KronBatch.S4B24.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B24.checked)))))
theorem markedF4B24 : allMarks F4B24M2.block idsF4B24 = true := by decide +kernel
theorem paidF4B24 : Complete F4B24M2.block := indexed coveredF4B24 markedF4B24

def idsF4B25 := (((F4B25M2.xs.map position) ++ (F4B25M0.xs.map position)) ++ ((F4B25M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B25.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B25.xs.map Direct.pos))))
theorem coveredF4B25 : Covers F4B25M2.block idsF4B25 := (collect (collect (fast (b := F4B25M2.block) (xs := F4B25M2.xs) Seven.unit24) (fast (b := F4B25M0.block) (xs := F4B25M0.xs) Seven.unit25)) (collect (fast (b := F4B25M1.block) (xs := F4B25M1.xs) Seven.unit26) (collect (share (b := F4B25M2.block) FamilyGroup.KronBatch.S4B25.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B25.checked)))))
theorem markedF4B25 : allMarks F4B25M2.block idsF4B25 = true := by decide +kernel
theorem paidF4B25 : Complete F4B25M2.block := indexed coveredF4B25 markedF4B25

def blocks := ((([F4B17M2.block] ++ [F4B18M2.block]) ++ ([F4B19M2.block] ++ [F4B20M2.block])) ++ (([F4B21M2.block] ++ [F4B22M2.block]) ++ ([F4B23M2.block] ++ ([F4B24M2.block] ++ [F4B25M2.block]))))
theorem paid : Ready blocks := (join (join (join (chunk paidF4B17) (chunk paidF4B18)) (join (chunk paidF4B19) (chunk paidF4B20))) (join (join (chunk paidF4B21) (chunk paidF4B22)) (join (chunk paidF4B23) (join (chunk paidF4B24) (chunk paidF4B25)))))
#print axioms paid
end Thomson18.Whole.Factor.Permute.Vector.FullSeven
