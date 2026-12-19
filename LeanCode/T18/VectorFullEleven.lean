import T18.D5MiniFusedProof
import T18.D5MiniVector
import T18.VectorBlocks
import T18.VectorEleven
import T18.DirectJobs.TailF2B00
import T18.DirectJobs.TailF3B00
import T18.DirectJobs.TailF4B00
import T18.VectorPilot
import T18.DirectJobs.TailF4B07
import T18.DirectJobs.TailF4B36
import T18.DirectJobs.TailF5B00

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.FullEleven
open Queue
set_option maxRecDepth 65536
set_option maxHeartbeats 75000000
set_option Elab.async false
def idsF2B00 := ((F2B00M2.xs.map position) ++ (Direct.TailF2B00.xs.map Direct.pos))
theorem coveredF2B00 : Covers F2B00M2.block idsF2B00 := (collect (fast (b := F2B00M2.block) (xs := F2B00M2.xs) Eleven.unit0) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF2B00.checked)))
theorem markedF2B00 : allMarks F2B00M2.block idsF2B00 = true := by decide +kernel
theorem paidF2B00 : Complete F2B00M2.block := indexed coveredF2B00 markedF2B00

def idsF3B00 := (((F3B00M2.xs.map position) ++ (F3B00M0.xs.map position)) ++ ((F3B00M1.xs.map position) ++ (Direct.TailF3B00.xs.map Direct.pos)))
theorem coveredF3B00 : Covers F3B00M2.block idsF3B00 := (collect (collect (fast (b := F3B00M2.block) (xs := F3B00M2.xs) Eleven.unit1) (fast (b := F3B00M0.block) (xs := F3B00M0.xs) Eleven.unit2)) (collect (fast (b := F3B00M1.block) (xs := F3B00M1.xs) Eleven.unit3) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF3B00.checked))))
theorem markedF3B00 : allMarks F3B00M2.block idsF3B00 = true := by decide +kernel
theorem paidF3B00 : Complete F3B00M2.block := indexed coveredF3B00 markedF3B00

def idsF4B00 := (((F4B00M2.xs.map position) ++ (F4B00M0.xs.map position)) ++ ((F4B00M1.xs.map position) ++ (Direct.TailF4B00.xs.map Direct.pos)))
theorem coveredF4B00 : Covers F4B00M2.block idsF4B00 := (collect (collect (fast (b := F4B00M2.block) (xs := F4B00M2.xs) Eleven.unit4) (fast (b := F4B00M0.block) (xs := F4B00M0.xs) Eleven.unit5)) (collect (fast (b := F4B00M1.block) (xs := F4B00M1.xs) Eleven.unit6) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B00.checked))))
theorem markedF4B00 : allMarks F4B00M2.block idsF4B00 = true := by decide +kernel
theorem paidF4B00 : Complete F4B00M2.block := indexed coveredF4B00 markedF4B00

def idsF4B07 := ((((F4B07M2.xs.map position) ++ ((F4B07M0.xs.map position) ++ (F4B07M1.xs.map position))) ++ (FamilyGroup.Pilot.B5.idx ++ (FamilyGroup.Pilot.B6.idx ++ FamilyGroup.Pilot.B7.idx))) ++ ((FamilyGroup.Pilot.B8.idx ++ (FamilyGroup.Pilot.B9.idx ++ FamilyGroup.Pilot.B10.idx)) ++ (FamilyGroup.Pilot.B11.idx ++ ((FamilyGroup.KronBatch.Extension.records.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B07.xs.map Direct.pos)))))
theorem coveredF4B07 : Covers F4B07M2.block idsF4B07 := (collect (collect (collect (fast (b := F4B07M2.block) (xs := F4B07M2.xs) Eleven.unit7) (collect (fast (b := F4B07M0.block) (xs := F4B07M0.xs) Eleven.unit8) (fast (b := F4B07M1.block) (xs := F4B07M1.xs) Eleven.unit9))) (collect (pilot_piece FamilyGroup.Pilot.B5.ok) (collect (pilot_piece FamilyGroup.Pilot.B6.ok) (pilot_piece FamilyGroup.Pilot.B7.ok)))) (collect (collect (pilot_piece FamilyGroup.Pilot.B8.ok) (collect (pilot_piece FamilyGroup.Pilot.B9.ok) (pilot_piece FamilyGroup.Pilot.B10.ok))) (collect (pilot_piece FamilyGroup.Pilot.B11.ok) (collect (share (b := F4B07M2.block) FamilyGroup.KronBatch.Extension.checked (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B07.checked))))))
theorem markedF4B07 : allMarks F4B07M2.block idsF4B07 = true := by decide +kernel
theorem paidF4B07 : Complete F4B07M2.block := indexed coveredF4B07 markedF4B07

def idsF4B36 := (((F4B36M2.xs.map position) ++ (F4B36M0.xs.map position)) ++ ((F4B36M1.xs.map position) ++ ((VP02.xs.map position) ++ (Direct.TailF4B36.xs.map Direct.pos))))
theorem coveredF4B36 : Covers F4B36M2.block idsF4B36 := (collect (collect (fast (b := F4B36M2.block) (xs := F4B36M2.xs) Eleven.unit10) (fast (b := F4B36M0.block) (xs := F4B36M0.xs) Eleven.unit11)) (collect (fast (b := F4B36M1.block) (xs := F4B36M1.xs) Eleven.unit12) (collect (fast (b := VP02.block) (xs := VP02.xs) checkP02) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B36.checked)))))
theorem markedF4B36 : allMarks F4B36M2.block idsF4B36 = true := by decide +kernel
theorem paidF4B36 : Complete F4B36M2.block := indexed coveredF4B36 markedF4B36

def idsF5B00 := (((F5B00M2.xs.map position) ++ (F5B00M0.xs.map position)) ++ ((F5B00M1.xs.map position) ++ (Direct.TailF5B00.xs.map Direct.pos)))
theorem coveredF5B00 : Covers F5B00M2.block idsF5B00 := (collect (collect (fast (b := F5B00M2.block) (xs := F5B00M2.xs) Eleven.unit13) (fast (b := F5B00M0.block) (xs := F5B00M0.xs) Eleven.unit14)) (collect (fast (b := F5B00M1.block) (xs := F5B00M1.xs) Eleven.unit15) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF5B00.checked))))
theorem markedF5B00 : allMarks F5B00M2.block idsF5B00 = true := by decide +kernel
theorem paidF5B00 : Complete F5B00M2.block := indexed coveredF5B00 markedF5B00

def blocks := (([F2B00M2.block] ++ ([F3B00M2.block] ++ [F4B00M2.block])) ++ ([F4B07M2.block] ++ ([F4B36M2.block] ++ [F5B00M2.block])))
theorem paid : Ready blocks := (join (join (chunk paidF2B00) (join (chunk paidF3B00) (chunk paidF4B00))) (join (chunk paidF4B07) (join (chunk paidF4B36) (chunk paidF5B00))))
#print axioms paid
end Thomson18.Whole.Factor.Permute.Vector.FullEleven
