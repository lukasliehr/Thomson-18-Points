import T18.VectorBlocks
import T18.VectorFifth
import T18.DirectJobs.TailF5B01
import T18.DirectJobs.TailF5B02
import T18.DirectJobs.TailF5B03
import T18.DirectJobs.TailF5B04
import T18.DirectJobs.TailF5B21
import T18.DirectJobs.TailF5B23
import T18.DirectJobs.TailF5B24
import T18.DirectJobs.TailF5B25

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.FullFifth
open Queue
set_option maxRecDepth 65536
set_option maxHeartbeats 75000000
set_option Elab.async false
def idsF5B01 := (((F5B01M2.xs.map position) ++ (F5B01M0.xs.map position)) ++ ((F5B01M1.xs.map position) ++ (Direct.TailF5B01.xs.map Direct.pos)))
theorem coveredF5B01 : Covers F5B01M2.block idsF5B01 := (collect (collect (fast (b := F5B01M2.block) (xs := F5B01M2.xs) Fifth.unit0) (fast (b := F5B01M0.block) (xs := F5B01M0.xs) Fifth.unit1)) (collect (fast (b := F5B01M1.block) (xs := F5B01M1.xs) Fifth.unit2) (direct Direct.TailF5B01.checked)))
theorem markedF5B01 : allMarks F5B01M2.block idsF5B01 = true := by decide +kernel
theorem paidF5B01 : Complete F5B01M2.block := indexed coveredF5B01 markedF5B01

def idsF5B02 := (((F5B02M2.xs.map position) ++ (F5B02M0.xs.map position)) ++ ((F5B02M1.xs.map position) ++ (Direct.TailF5B02.xs.map Direct.pos)))
theorem coveredF5B02 : Covers F5B02M2.block idsF5B02 := (collect (collect (fast (b := F5B02M2.block) (xs := F5B02M2.xs) Fifth.unit3) (fast (b := F5B02M0.block) (xs := F5B02M0.xs) Fifth.unit4)) (collect (fast (b := F5B02M1.block) (xs := F5B02M1.xs) Fifth.unit5) (direct Direct.TailF5B02.checked)))
theorem markedF5B02 : allMarks F5B02M2.block idsF5B02 = true := by decide +kernel
theorem paidF5B02 : Complete F5B02M2.block := indexed coveredF5B02 markedF5B02

def idsF5B03 := (((F5B03M2.xs.map position) ++ (F5B03M0.xs.map position)) ++ ((F5B03M1.xs.map position) ++ (Direct.TailF5B03.xs.map Direct.pos)))
theorem coveredF5B03 : Covers F5B03M2.block idsF5B03 := (collect (collect (fast (b := F5B03M2.block) (xs := F5B03M2.xs) Fifth.unit6) (fast (b := F5B03M0.block) (xs := F5B03M0.xs) Fifth.unit7)) (collect (fast (b := F5B03M1.block) (xs := F5B03M1.xs) Fifth.unit8) (direct Direct.TailF5B03.checked)))
theorem markedF5B03 : allMarks F5B03M2.block idsF5B03 = true := by decide +kernel
theorem paidF5B03 : Complete F5B03M2.block := indexed coveredF5B03 markedF5B03

def idsF5B04 := (((F5B04M2.xs.map position) ++ (F5B04M0.xs.map position)) ++ ((F5B04M1.xs.map position) ++ (Direct.TailF5B04.xs.map Direct.pos)))
theorem coveredF5B04 : Covers F5B04M2.block idsF5B04 := (collect (collect (fast (b := F5B04M2.block) (xs := F5B04M2.xs) Fifth.unit9) (fast (b := F5B04M0.block) (xs := F5B04M0.xs) Fifth.unit10)) (collect (fast (b := F5B04M1.block) (xs := F5B04M1.xs) Fifth.unit11) (direct Direct.TailF5B04.checked)))
theorem markedF5B04 : allMarks F5B04M2.block idsF5B04 = true := by decide +kernel
theorem paidF5B04 : Complete F5B04M2.block := indexed coveredF5B04 markedF5B04

def idsF5B21 := (((F5B21M2.xs.map position) ++ (F5B21M0.xs.map position)) ++ ((F5B21M1.xs.map position) ++ (Direct.TailF5B21.xs.map Direct.pos)))
theorem coveredF5B21 : Covers F5B21M2.block idsF5B21 := (collect (collect (fast (b := F5B21M2.block) (xs := F5B21M2.xs) Fifth.unit12) (fast (b := F5B21M0.block) (xs := F5B21M0.xs) Fifth.unit13)) (collect (fast (b := F5B21M1.block) (xs := F5B21M1.xs) Fifth.unit14) (direct Direct.TailF5B21.checked)))
theorem markedF5B21 : allMarks F5B21M2.block idsF5B21 = true := by decide +kernel
theorem paidF5B21 : Complete F5B21M2.block := indexed coveredF5B21 markedF5B21

def idsF5B23 := (((F5B23M2.xs.map position) ++ (F5B23M0.xs.map position)) ++ ((F5B23M1.xs.map position) ++ (Direct.TailF5B23.xs.map Direct.pos)))
theorem coveredF5B23 : Covers F5B23M2.block idsF5B23 := (collect (collect (fast (b := F5B23M2.block) (xs := F5B23M2.xs) Fifth.unit15) (fast (b := F5B23M0.block) (xs := F5B23M0.xs) Fifth.unit16)) (collect (fast (b := F5B23M1.block) (xs := F5B23M1.xs) Fifth.unit17) (direct Direct.TailF5B23.checked)))
theorem markedF5B23 : allMarks F5B23M2.block idsF5B23 = true := by decide +kernel
theorem paidF5B23 : Complete F5B23M2.block := indexed coveredF5B23 markedF5B23

def idsF5B24 := (((F5B24M2.xs.map position) ++ (F5B24M0.xs.map position)) ++ ((F5B24M1.xs.map position) ++ (Direct.TailF5B24.xs.map Direct.pos)))
theorem coveredF5B24 : Covers F5B24M2.block idsF5B24 := (collect (collect (fast (b := F5B24M2.block) (xs := F5B24M2.xs) Fifth.unit18) (fast (b := F5B24M0.block) (xs := F5B24M0.xs) Fifth.unit19)) (collect (fast (b := F5B24M1.block) (xs := F5B24M1.xs) Fifth.unit20) (direct Direct.TailF5B24.checked)))
theorem markedF5B24 : allMarks F5B24M2.block idsF5B24 = true := by decide +kernel
theorem paidF5B24 : Complete F5B24M2.block := indexed coveredF5B24 markedF5B24

def idsF5B25 := ((F5B25M2.xs.map position) ++ ((F5B25M0.xs.map position) ++ (Direct.TailF5B25.xs.map Direct.pos)))
theorem coveredF5B25 : Covers F5B25M2.block idsF5B25 := (collect (fast (b := F5B25M2.block) (xs := F5B25M2.xs) Fifth.unit21) (collect (fast (b := F5B25M0.block) (xs := F5B25M0.xs) Fifth.unit22) (direct Direct.TailF5B25.checked)))
theorem markedF5B25 : allMarks F5B25M2.block idsF5B25 = true := by decide +kernel
theorem paidF5B25 : Complete F5B25M2.block := indexed coveredF5B25 markedF5B25

def blocks := ((([F5B01M2.block] ++ [F5B02M2.block]) ++ ([F5B03M2.block] ++ [F5B04M2.block])) ++ (([F5B21M2.block] ++ [F5B23M2.block]) ++ ([F5B24M2.block] ++ [F5B25M2.block])))
theorem paid : Ready blocks := (join (join (join (chunk paidF5B01) (chunk paidF5B02)) (join (chunk paidF5B03) (chunk paidF5B04))) (join (join (chunk paidF5B21) (chunk paidF5B23)) (join (chunk paidF5B24) (chunk paidF5B25))))
#print axioms paid
end Thomson18.Whole.Factor.Permute.Vector.FullFifth
