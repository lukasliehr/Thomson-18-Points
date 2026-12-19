import T18.D5MiniFusedProof
import T18.D5MiniVector
import T18.VectorBlocks
import T18.VectorEight
import T18.VectorShared
import T18.Sweep.S4B26
import T18.DirectJobs.TailF4B26
import T18.Sweep.S4B27
import T18.DirectJobs.TailF4B27
import T18.Sweep.S4B28
import T18.DirectJobs.TailF4B28
import T18.Sweep.S4B29
import T18.DirectJobs.TailF4B29
import T18.Sweep.S4B30
import T18.DirectJobs.TailF4B30
import T18.Sweep.S4B31
import T18.DirectJobs.TailF4B31
import T18.Sweep.S4B32
import T18.DirectJobs.TailF4B32
import T18.Sweep.S4B33
import T18.DirectJobs.TailF4B33
import T18.Sweep.S4B34
import T18.DirectJobs.TailF4B34
import T18.Sweep.S4B35
import T18.DirectJobs.TailF4B35

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.FullEight
open Queue
set_option maxRecDepth 65536
set_option maxHeartbeats 75000000
set_option Elab.async false
def idsF4B26 := (((F4B26M2.xs.map position) ++ (F4B26M0.xs.map position)) ++ ((F4B26M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B26.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B26.xs.map Direct.pos))))
theorem coveredF4B26 : Covers F4B26M2.block idsF4B26 := (collect (collect (fast (b := F4B26M2.block) (xs := F4B26M2.xs) Eight.unit0) (fast (b := F4B26M0.block) (xs := F4B26M0.xs) Eight.unit1)) (collect (fast (b := F4B26M1.block) (xs := F4B26M1.xs) Eight.unit2) (collect (share (b := F4B26M2.block) FamilyGroup.KronBatch.S4B26.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B26.checked)))))
theorem markedF4B26 : allMarks F4B26M2.block idsF4B26 = true := by decide +kernel
theorem paidF4B26 : Complete F4B26M2.block := indexed coveredF4B26 markedF4B26

def idsF4B27 := (((F4B27M2.xs.map position) ++ (F4B27M0.xs.map position)) ++ ((F4B27M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B27.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B27.xs.map Direct.pos))))
theorem coveredF4B27 : Covers F4B27M2.block idsF4B27 := (collect (collect (fast (b := F4B27M2.block) (xs := F4B27M2.xs) Eight.unit3) (fast (b := F4B27M0.block) (xs := F4B27M0.xs) Eight.unit4)) (collect (fast (b := F4B27M1.block) (xs := F4B27M1.xs) Eight.unit5) (collect (share (b := F4B27M2.block) FamilyGroup.KronBatch.S4B27.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B27.checked)))))
theorem markedF4B27 : allMarks F4B27M2.block idsF4B27 = true := by decide +kernel
theorem paidF4B27 : Complete F4B27M2.block := indexed coveredF4B27 markedF4B27

def idsF4B28 := (((F4B28M2.xs.map position) ++ (F4B28M0.xs.map position)) ++ ((F4B28M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B28.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B28.xs.map Direct.pos))))
theorem coveredF4B28 : Covers F4B28M2.block idsF4B28 := (collect (collect (fast (b := F4B28M2.block) (xs := F4B28M2.xs) Eight.unit6) (fast (b := F4B28M0.block) (xs := F4B28M0.xs) Eight.unit7)) (collect (fast (b := F4B28M1.block) (xs := F4B28M1.xs) Eight.unit8) (collect (share (b := F4B28M2.block) FamilyGroup.KronBatch.S4B28.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B28.checked)))))
theorem markedF4B28 : allMarks F4B28M2.block idsF4B28 = true := by decide +kernel
theorem paidF4B28 : Complete F4B28M2.block := indexed coveredF4B28 markedF4B28

def idsF4B29 := (((F4B29M2.xs.map position) ++ (F4B29M0.xs.map position)) ++ ((F4B29M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B29.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B29.xs.map Direct.pos))))
theorem coveredF4B29 : Covers F4B29M2.block idsF4B29 := (collect (collect (fast (b := F4B29M2.block) (xs := F4B29M2.xs) Eight.unit9) (fast (b := F4B29M0.block) (xs := F4B29M0.xs) Eight.unit10)) (collect (fast (b := F4B29M1.block) (xs := F4B29M1.xs) Eight.unit11) (collect (share (b := F4B29M2.block) FamilyGroup.KronBatch.S4B29.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B29.checked)))))
theorem markedF4B29 : allMarks F4B29M2.block idsF4B29 = true := by decide +kernel
theorem paidF4B29 : Complete F4B29M2.block := indexed coveredF4B29 markedF4B29

def idsF4B30 := (((F4B30M2.xs.map position) ++ (F4B30M0.xs.map position)) ++ ((F4B30M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B30.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B30.xs.map Direct.pos))))
theorem coveredF4B30 : Covers F4B30M2.block idsF4B30 := (collect (collect (fast (b := F4B30M2.block) (xs := F4B30M2.xs) Eight.unit12) (fast (b := F4B30M0.block) (xs := F4B30M0.xs) Eight.unit13)) (collect (fast (b := F4B30M1.block) (xs := F4B30M1.xs) Eight.unit14) (collect (share (b := F4B30M2.block) FamilyGroup.KronBatch.S4B30.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B30.checked)))))
theorem markedF4B30 : allMarks F4B30M2.block idsF4B30 = true := by decide +kernel
theorem paidF4B30 : Complete F4B30M2.block := indexed coveredF4B30 markedF4B30

def idsF4B31 := (((F4B31M2.xs.map position) ++ (F4B31M0.xs.map position)) ++ ((F4B31M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B31.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B31.xs.map Direct.pos))))
theorem coveredF4B31 : Covers F4B31M2.block idsF4B31 := (collect (collect (fast (b := F4B31M2.block) (xs := F4B31M2.xs) Eight.unit15) (fast (b := F4B31M0.block) (xs := F4B31M0.xs) Eight.unit16)) (collect (fast (b := F4B31M1.block) (xs := F4B31M1.xs) Eight.unit17) (collect (share (b := F4B31M2.block) FamilyGroup.KronBatch.S4B31.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B31.checked)))))
theorem markedF4B31 : allMarks F4B31M2.block idsF4B31 = true := by decide +kernel
theorem paidF4B31 : Complete F4B31M2.block := indexed coveredF4B31 markedF4B31

def idsF4B32 := (((F4B32M2.xs.map position) ++ (F4B32M0.xs.map position)) ++ ((F4B32M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B32.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B32.xs.map Direct.pos))))
theorem coveredF4B32 : Covers F4B32M2.block idsF4B32 := (collect (collect (fast (b := F4B32M2.block) (xs := F4B32M2.xs) Eight.unit18) (fast (b := F4B32M0.block) (xs := F4B32M0.xs) Eight.unit19)) (collect (fast (b := F4B32M1.block) (xs := F4B32M1.xs) Eight.unit20) (collect (share (b := F4B32M2.block) FamilyGroup.KronBatch.S4B32.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B32.checked)))))
theorem markedF4B32 : allMarks F4B32M2.block idsF4B32 = true := by decide +kernel
theorem paidF4B32 : Complete F4B32M2.block := indexed coveredF4B32 markedF4B32

def idsF4B33 := (((F4B33M2.xs.map position) ++ (F4B33M0.xs.map position)) ++ ((F4B33M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B33.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B33.xs.map Direct.pos))))
theorem coveredF4B33 : Covers F4B33M2.block idsF4B33 := (collect (collect (fast (b := F4B33M2.block) (xs := F4B33M2.xs) Eight.unit21) (fast (b := F4B33M0.block) (xs := F4B33M0.xs) Eight.unit22)) (collect (fast (b := F4B33M1.block) (xs := F4B33M1.xs) Eight.unit23) (collect (share (b := F4B33M2.block) FamilyGroup.KronBatch.S4B33.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B33.checked)))))
theorem markedF4B33 : allMarks F4B33M2.block idsF4B33 = true := by decide +kernel
theorem paidF4B33 : Complete F4B33M2.block := indexed coveredF4B33 markedF4B33

def idsF4B34 := (((F4B34M2.xs.map position) ++ (F4B34M0.xs.map position)) ++ ((F4B34M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B34.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B34.xs.map Direct.pos))))
theorem coveredF4B34 : Covers F4B34M2.block idsF4B34 := (collect (collect (fast (b := F4B34M2.block) (xs := F4B34M2.xs) Eight.unit24) (fast (b := F4B34M0.block) (xs := F4B34M0.xs) Eight.unit25)) (collect (fast (b := F4B34M1.block) (xs := F4B34M1.xs) Eight.unit26) (collect (share (b := F4B34M2.block) FamilyGroup.KronBatch.S4B34.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B34.checked)))))
theorem markedF4B34 : allMarks F4B34M2.block idsF4B34 = true := by decide +kernel
theorem paidF4B34 : Complete F4B34M2.block := indexed coveredF4B34 markedF4B34

def idsF4B35 := (((F4B35M2.xs.map position) ++ (F4B35M0.xs.map position)) ++ ((F4B35M1.xs.map position) ++ ((FamilyGroup.KronBatch.S4B35.rs.flatMap FamilyGroup.Record.indices) ++ (Direct.TailF4B35.xs.map Direct.pos))))
theorem coveredF4B35 : Covers F4B35M2.block idsF4B35 := (collect (collect (fast (b := F4B35M2.block) (xs := F4B35M2.xs) Eight.unit27) (fast (b := F4B35M0.block) (xs := F4B35M0.xs) Eight.unit28)) (collect (fast (b := F4B35M1.block) (xs := F4B35M1.xs) Eight.unit29) (collect (share (b := F4B35M2.block) FamilyGroup.KronBatch.S4B35.paid (by decide +kernel)) (positiveDirect (Direct.Mini.Fused.valid_positive Direct.TailF4B35.checked)))))
theorem markedF4B35 : allMarks F4B35M2.block idsF4B35 = true := by decide +kernel
theorem paidF4B35 : Complete F4B35M2.block := indexed coveredF4B35 markedF4B35

def blocks := ((([F4B26M2.block] ++ [F4B27M2.block]) ++ ([F4B28M2.block] ++ ([F4B29M2.block] ++ [F4B30M2.block]))) ++ (([F4B31M2.block] ++ [F4B32M2.block]) ++ ([F4B33M2.block] ++ ([F4B34M2.block] ++ [F4B35M2.block]))))
theorem paid : Ready blocks := (join (join (join (chunk paidF4B26) (chunk paidF4B27)) (join (chunk paidF4B28) (join (chunk paidF4B29) (chunk paidF4B30)))) (join (join (chunk paidF4B31) (chunk paidF4B32)) (join (chunk paidF4B33) (join (chunk paidF4B34) (chunk paidF4B35)))))
#print axioms paid
end Thomson18.Whole.Factor.Permute.Vector.FullEight
