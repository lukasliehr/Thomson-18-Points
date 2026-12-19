import T18.VectorBlocks
import T18.VectorFourth
import T18.DirectJobs.TailF4B01
import T18.DirectJobs.TailF4B02
import T18.DirectJobs.TailF4B03
import T18.DirectJobs.TailF4B04
import T18.DirectJobs.TailF4B05
import T18.DirectJobs.TailF4B06
import T18.DirectJobs.TailF4B38
import T18.DirectJobs.TailF4B39

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.FullFourth
open Queue
set_option maxRecDepth 65536
set_option maxHeartbeats 75000000
set_option Elab.async false
def idsF4B01 := (((F4B01M2.xs.map position) ++ (F4B01M0.xs.map position)) ++ ((F4B01M1.xs.map position) ++ (Direct.TailF4B01.xs.map Direct.pos)))
theorem coveredF4B01 : Covers F4B01M2.block idsF4B01 := (collect (collect (fast (b := F4B01M2.block) (xs := F4B01M2.xs) Fourth.unit0) (fast (b := F4B01M0.block) (xs := F4B01M0.xs) Fourth.unit1)) (collect (fast (b := F4B01M1.block) (xs := F4B01M1.xs) Fourth.unit2) (direct Direct.TailF4B01.checked)))
theorem markedF4B01 : allMarks F4B01M2.block idsF4B01 = true := by decide +kernel
theorem paidF4B01 : Complete F4B01M2.block := indexed coveredF4B01 markedF4B01

def idsF4B02 := (((F4B02M2.xs.map position) ++ (F4B02M0.xs.map position)) ++ ((F4B02M1.xs.map position) ++ (Direct.TailF4B02.xs.map Direct.pos)))
theorem coveredF4B02 : Covers F4B02M2.block idsF4B02 := (collect (collect (fast (b := F4B02M2.block) (xs := F4B02M2.xs) Fourth.unit3) (fast (b := F4B02M0.block) (xs := F4B02M0.xs) Fourth.unit4)) (collect (fast (b := F4B02M1.block) (xs := F4B02M1.xs) Fourth.unit5) (direct Direct.TailF4B02.checked)))
theorem markedF4B02 : allMarks F4B02M2.block idsF4B02 = true := by decide +kernel
theorem paidF4B02 : Complete F4B02M2.block := indexed coveredF4B02 markedF4B02

def idsF4B03 := (((F4B03M2.xs.map position) ++ (F4B03M0.xs.map position)) ++ ((F4B03M1.xs.map position) ++ (Direct.TailF4B03.xs.map Direct.pos)))
theorem coveredF4B03 : Covers F4B03M2.block idsF4B03 := (collect (collect (fast (b := F4B03M2.block) (xs := F4B03M2.xs) Fourth.unit6) (fast (b := F4B03M0.block) (xs := F4B03M0.xs) Fourth.unit7)) (collect (fast (b := F4B03M1.block) (xs := F4B03M1.xs) Fourth.unit8) (direct Direct.TailF4B03.checked)))
theorem markedF4B03 : allMarks F4B03M2.block idsF4B03 = true := by decide +kernel
theorem paidF4B03 : Complete F4B03M2.block := indexed coveredF4B03 markedF4B03

def idsF4B04 := (((F4B04M2.xs.map position) ++ (F4B04M0.xs.map position)) ++ ((F4B04M1.xs.map position) ++ (Direct.TailF4B04.xs.map Direct.pos)))
theorem coveredF4B04 : Covers F4B04M2.block idsF4B04 := (collect (collect (fast (b := F4B04M2.block) (xs := F4B04M2.xs) Fourth.unit9) (fast (b := F4B04M0.block) (xs := F4B04M0.xs) Fourth.unit10)) (collect (fast (b := F4B04M1.block) (xs := F4B04M1.xs) Fourth.unit11) (direct Direct.TailF4B04.checked)))
theorem markedF4B04 : allMarks F4B04M2.block idsF4B04 = true := by decide +kernel
theorem paidF4B04 : Complete F4B04M2.block := indexed coveredF4B04 markedF4B04

def idsF4B05 := (((F4B05M2.xs.map position) ++ (F4B05M0.xs.map position)) ++ ((F4B05M1.xs.map position) ++ (Direct.TailF4B05.xs.map Direct.pos)))
theorem coveredF4B05 : Covers F4B05M2.block idsF4B05 := (collect (collect (fast (b := F4B05M2.block) (xs := F4B05M2.xs) Fourth.unit12) (fast (b := F4B05M0.block) (xs := F4B05M0.xs) Fourth.unit13)) (collect (fast (b := F4B05M1.block) (xs := F4B05M1.xs) Fourth.unit14) (direct Direct.TailF4B05.checked)))
theorem markedF4B05 : allMarks F4B05M2.block idsF4B05 = true := by decide +kernel
theorem paidF4B05 : Complete F4B05M2.block := indexed coveredF4B05 markedF4B05

def idsF4B06 := (((F4B06M2.xs.map position) ++ (F4B06M0.xs.map position)) ++ ((F4B06M1.xs.map position) ++ (Direct.TailF4B06.xs.map Direct.pos)))
theorem coveredF4B06 : Covers F4B06M2.block idsF4B06 := (collect (collect (fast (b := F4B06M2.block) (xs := F4B06M2.xs) Fourth.unit15) (fast (b := F4B06M0.block) (xs := F4B06M0.xs) Fourth.unit16)) (collect (fast (b := F4B06M1.block) (xs := F4B06M1.xs) Fourth.unit17) (direct Direct.TailF4B06.checked)))
theorem markedF4B06 : allMarks F4B06M2.block idsF4B06 = true := by decide +kernel
theorem paidF4B06 : Complete F4B06M2.block := indexed coveredF4B06 markedF4B06

def idsF4B38 := (((F4B38M2.xs.map position) ++ (F4B38M0.xs.map position)) ++ ((F4B38M1.xs.map position) ++ (Direct.TailF4B38.xs.map Direct.pos)))
theorem coveredF4B38 : Covers F4B38M2.block idsF4B38 := (collect (collect (fast (b := F4B38M2.block) (xs := F4B38M2.xs) Fourth.unit18) (fast (b := F4B38M0.block) (xs := F4B38M0.xs) Fourth.unit19)) (collect (fast (b := F4B38M1.block) (xs := F4B38M1.xs) Fourth.unit20) (direct Direct.TailF4B38.checked)))
theorem markedF4B38 : allMarks F4B38M2.block idsF4B38 = true := by decide +kernel
theorem paidF4B38 : Complete F4B38M2.block := indexed coveredF4B38 markedF4B38

def idsF4B39 := (((F4B39M2.xs.map position) ++ (F4B39M0.xs.map position)) ++ ((F4B39M1.xs.map position) ++ (Direct.TailF4B39.xs.map Direct.pos)))
theorem coveredF4B39 : Covers F4B39M2.block idsF4B39 := (collect (collect (fast (b := F4B39M2.block) (xs := F4B39M2.xs) Fourth.unit21) (fast (b := F4B39M0.block) (xs := F4B39M0.xs) Fourth.unit22)) (collect (fast (b := F4B39M1.block) (xs := F4B39M1.xs) Fourth.unit23) (direct Direct.TailF4B39.checked)))
theorem markedF4B39 : allMarks F4B39M2.block idsF4B39 = true := by decide +kernel
theorem paidF4B39 : Complete F4B39M2.block := indexed coveredF4B39 markedF4B39

def idsF4B40 := (F4B40M2.xs.map position)
theorem coveredF4B40 : Covers F4B40M2.block idsF4B40 := (fast (b := F4B40M2.block) (xs := F4B40M2.xs) Fourth.unit24)
theorem markedF4B40 : allMarks F4B40M2.block idsF4B40 = true := by decide +kernel
theorem paidF4B40 : Complete F4B40M2.block := indexed coveredF4B40 markedF4B40

def blocks := ((([F4B01M2.block] ++ [F4B02M2.block]) ++ ([F4B03M2.block] ++ [F4B04M2.block])) ++ (([F4B05M2.block] ++ [F4B06M2.block]) ++ ([F4B38M2.block] ++ ([F4B39M2.block] ++ [F4B40M2.block]))))
theorem paid : Ready blocks := (join (join (join (chunk paidF4B01) (chunk paidF4B02)) (join (chunk paidF4B03) (chunk paidF4B04))) (join (join (chunk paidF4B05) (chunk paidF4B06)) (join (chunk paidF4B38) (join (chunk paidF4B39) (chunk paidF4B40)))))
#print axioms paid
end Thomson18.Whole.Factor.Permute.Vector.FullFourth
