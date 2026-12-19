import T18.D5MiniFusedProof
import T18.D5MiniVector
import T18.VectorBlocks
import T18.VectorTen
import T18.VectorShared
import T18.Sweep.S5B13
import T18.DirectJobs.TailF5B13
import T18.Sweep.S5B14
import T18.DirectJobs.TailF5B14
import T18.Sweep.S5B15
import T18.DirectJobs.TailF5B15
import T18.Sweep.S5B16
import T18.DirectJobs.TailF5B16
import T18.Sweep.S5B17
import T18.DirectJobs.TailF5B17
import T18.Sweep.S5B18
import T18.DirectJobs.TailF5B18
import T18.Sweep.S5B19
import T18.DirectJobs.TailF5B19
import T18.Sweep.S5B20
import T18.DirectJobs.TailF5B20

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.FullTen
open Queue
set_option maxRecDepth 65536
set_option maxHeartbeats 75000000
set_option Elab.async false
def idsF5B13 := (((F5B13M2.xs.map position) ++ (F5B13M0.xs.map position)) ++ ((F5B13M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B13.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B13.xs.map Direct.pos))))
theorem coveredF5B13 : Covers F5B13M2.block idsF5B13 := (collect (collect (fast (b := F5B13M2.block) (xs := F5B13M2.xs) Ten.unit0) (fast (b := F5B13M0.block) (xs := F5B13M0.xs) Ten.unit1)) (collect (fast (b := F5B13M1.block) (xs := F5B13M1.xs) Ten.unit2) (collect (share (b := F5B13M2.block) FamilyGroup.KronBatch.S5B13.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B13.checked)))))
theorem markedF5B13 : allMarks F5B13M2.block idsF5B13 = true := by decide +kernel
theorem paidF5B13 : Complete F5B13M2.block := indexed coveredF5B13 markedF5B13

def idsF5B14 := (((F5B14M2.xs.map position) ++ (F5B14M0.xs.map position)) ++ ((F5B14M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B14.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B14.xs.map Direct.pos))))
theorem coveredF5B14 : Covers F5B14M2.block idsF5B14 := (collect (collect (fast (b := F5B14M2.block) (xs := F5B14M2.xs) Ten.unit3) (fast (b := F5B14M0.block) (xs := F5B14M0.xs) Ten.unit4)) (collect (fast (b := F5B14M1.block) (xs := F5B14M1.xs) Ten.unit5) (collect (share (b := F5B14M2.block) FamilyGroup.KronBatch.S5B14.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B14.checked)))))
theorem markedF5B14 : allMarks F5B14M2.block idsF5B14 = true := by decide +kernel
theorem paidF5B14 : Complete F5B14M2.block := indexed coveredF5B14 markedF5B14

def idsF5B15 := (((F5B15M2.xs.map position) ++ (F5B15M0.xs.map position)) ++ ((F5B15M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B15.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B15.xs.map Direct.pos))))
theorem coveredF5B15 : Covers F5B15M2.block idsF5B15 := (collect (collect (fast (b := F5B15M2.block) (xs := F5B15M2.xs) Ten.unit6) (fast (b := F5B15M0.block) (xs := F5B15M0.xs) Ten.unit7)) (collect (fast (b := F5B15M1.block) (xs := F5B15M1.xs) Ten.unit8) (collect (share (b := F5B15M2.block) FamilyGroup.KronBatch.S5B15.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B15.checked)))))
theorem markedF5B15 : allMarks F5B15M2.block idsF5B15 = true := by decide +kernel
theorem paidF5B15 : Complete F5B15M2.block := indexed coveredF5B15 markedF5B15

def idsF5B16 := (((F5B16M2.xs.map position) ++ (F5B16M0.xs.map position)) ++ ((F5B16M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B16.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B16.xs.map Direct.pos))))
theorem coveredF5B16 : Covers F5B16M2.block idsF5B16 := (collect (collect (fast (b := F5B16M2.block) (xs := F5B16M2.xs) Ten.unit9) (fast (b := F5B16M0.block) (xs := F5B16M0.xs) Ten.unit10)) (collect (fast (b := F5B16M1.block) (xs := F5B16M1.xs) Ten.unit11) (collect (share (b := F5B16M2.block) FamilyGroup.KronBatch.S5B16.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B16.checked)))))
theorem markedF5B16 : allMarks F5B16M2.block idsF5B16 = true := by decide +kernel
theorem paidF5B16 : Complete F5B16M2.block := indexed coveredF5B16 markedF5B16

def idsF5B17 := (((F5B17M2.xs.map position) ++ (F5B17M0.xs.map position)) ++ ((F5B17M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B17.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B17.xs.map Direct.pos))))
theorem coveredF5B17 : Covers F5B17M2.block idsF5B17 := (collect (collect (fast (b := F5B17M2.block) (xs := F5B17M2.xs) Ten.unit12) (fast (b := F5B17M0.block) (xs := F5B17M0.xs) Ten.unit13)) (collect (fast (b := F5B17M1.block) (xs := F5B17M1.xs) Ten.unit14) (collect (share (b := F5B17M2.block) FamilyGroup.KronBatch.S5B17.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B17.checked)))))
theorem markedF5B17 : allMarks F5B17M2.block idsF5B17 = true := by decide +kernel
theorem paidF5B17 : Complete F5B17M2.block := indexed coveredF5B17 markedF5B17

def idsF5B18 := (((F5B18M2.xs.map position) ++ (F5B18M0.xs.map position)) ++ ((F5B18M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B18.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B18.xs.map Direct.pos))))
theorem coveredF5B18 : Covers F5B18M2.block idsF5B18 := (collect (collect (fast (b := F5B18M2.block) (xs := F5B18M2.xs) Ten.unit15) (fast (b := F5B18M0.block) (xs := F5B18M0.xs) Ten.unit16)) (collect (fast (b := F5B18M1.block) (xs := F5B18M1.xs) Ten.unit17) (collect (share (b := F5B18M2.block) FamilyGroup.KronBatch.S5B18.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B18.checked)))))
theorem markedF5B18 : allMarks F5B18M2.block idsF5B18 = true := by decide +kernel
theorem paidF5B18 : Complete F5B18M2.block := indexed coveredF5B18 markedF5B18

def idsF5B19 := (((F5B19M2.xs.map position) ++ (F5B19M0.xs.map position)) ++ ((F5B19M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B19.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B19.xs.map Direct.pos))))
theorem coveredF5B19 : Covers F5B19M2.block idsF5B19 := (collect (collect (fast (b := F5B19M2.block) (xs := F5B19M2.xs) Ten.unit18) (fast (b := F5B19M0.block) (xs := F5B19M0.xs) Ten.unit19)) (collect (fast (b := F5B19M1.block) (xs := F5B19M1.xs) Ten.unit20) (collect (share (b := F5B19M2.block) FamilyGroup.KronBatch.S5B19.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B19.checked)))))
theorem markedF5B19 : allMarks F5B19M2.block idsF5B19 = true := by decide +kernel
theorem paidF5B19 : Complete F5B19M2.block := indexed coveredF5B19 markedF5B19

def idsF5B20 := (((F5B20M2.xs.map position) ++ (F5B20M0.xs.map position)) ++ ((F5B20M1.xs.map position) ++ ((FamilyGroup.KronBatch.S5B20.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF5B20.xs.map Direct.pos))))
theorem coveredF5B20 : Covers F5B20M2.block idsF5B20 := (collect (collect (fast (b := F5B20M2.block) (xs := F5B20M2.xs) Ten.unit21) (fast (b := F5B20M0.block) (xs := F5B20M0.xs) Ten.unit22)) (collect (fast (b := F5B20M1.block) (xs := F5B20M1.xs) Ten.unit23) (collect (share (b := F5B20M2.block) FamilyGroup.KronBatch.S5B20.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B20.checked)))))
theorem markedF5B20 : allMarks F5B20M2.block idsF5B20 = true := by decide +kernel
theorem paidF5B20 : Complete F5B20M2.block := indexed coveredF5B20 markedF5B20

def blocks := ((([F5B13M2.block] ++ [F5B14M2.block]) ++ ([F5B15M2.block] ++ [F5B16M2.block])) ++ (([F5B17M2.block] ++ [F5B18M2.block]) ++ ([F5B19M2.block] ++ [F5B20M2.block])))
theorem paid : Ready blocks := (join (join (join (chunk paidF5B13) (chunk paidF5B14)) (join (chunk paidF5B15) (chunk paidF5B16))) (join (join (chunk paidF5B17) (chunk paidF5B18)) (join (chunk paidF5B19) (chunk paidF5B20))))
#print axioms paid
end Thomson18.Whole.Factor.Permute.Vector.FullTen
