import T18.VectorBlocks
import T18.VectorThird
import T18.DirectJobs.TailF3B01
import T18.DirectJobs.TailF3B02
import T18.DirectJobs.TailF3B03
import T18.DirectJobs.TailF3B04
import T18.DirectJobs.TailF3B05
import T18.DirectJobs.TailF3B07
import T18.DirectJobs.TailF3B08
import T18.DirectJobs.TailF3B09
import T18.DirectJobs.TailF3B10
import T18.DirectJobs.TailF3B11

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.FullThird
open Queue
set_option maxRecDepth 65536
set_option maxHeartbeats 75000000
set_option Elab.async false
def idsF3B01 := ((F3B01M2.xs.map position) ++ ((F3B01M0.xs.map position) ++ (Direct.TailF3B01.xs.map Direct.pos)))
theorem coveredF3B01 : Covers F3B01M2.block idsF3B01 := (collect (fast (b := F3B01M2.block) (xs := F3B01M2.xs) Third.unit0) (collect (fast (b := F3B01M0.block) (xs := F3B01M0.xs) Third.unit1) (direct Direct.TailF3B01.checked)))
theorem markedF3B01 : allMarks F3B01M2.block idsF3B01 = true := by decide +kernel
theorem paidF3B01 : Complete F3B01M2.block := indexed coveredF3B01 markedF3B01

def idsF3B02 := (((F3B02M2.xs.map position) ++ (F3B02M0.xs.map position)) ++ ((F3B02M1.xs.map position) ++ (Direct.TailF3B02.xs.map Direct.pos)))
theorem coveredF3B02 : Covers F3B02M2.block idsF3B02 := (collect (collect (fast (b := F3B02M2.block) (xs := F3B02M2.xs) Third.unit2) (fast (b := F3B02M0.block) (xs := F3B02M0.xs) Third.unit3)) (collect (fast (b := F3B02M1.block) (xs := F3B02M1.xs) Third.unit4) (direct Direct.TailF3B02.checked)))
theorem markedF3B02 : allMarks F3B02M2.block idsF3B02 = true := by decide +kernel
theorem paidF3B02 : Complete F3B02M2.block := indexed coveredF3B02 markedF3B02

def idsF3B03 := ((F3B03M2.xs.map position) ++ ((F3B03M0.xs.map position) ++ (Direct.TailF3B03.xs.map Direct.pos)))
theorem coveredF3B03 : Covers F3B03M2.block idsF3B03 := (collect (fast (b := F3B03M2.block) (xs := F3B03M2.xs) Third.unit5) (collect (fast (b := F3B03M0.block) (xs := F3B03M0.xs) Third.unit6) (direct Direct.TailF3B03.checked)))
theorem markedF3B03 : allMarks F3B03M2.block idsF3B03 = true := by decide +kernel
theorem paidF3B03 : Complete F3B03M2.block := indexed coveredF3B03 markedF3B03

def idsF3B04 := (((F3B04M2.xs.map position) ++ (F3B04M0.xs.map position)) ++ ((F3B04M1.xs.map position) ++ (Direct.TailF3B04.xs.map Direct.pos)))
theorem coveredF3B04 : Covers F3B04M2.block idsF3B04 := (collect (collect (fast (b := F3B04M2.block) (xs := F3B04M2.xs) Third.unit7) (fast (b := F3B04M0.block) (xs := F3B04M0.xs) Third.unit8)) (collect (fast (b := F3B04M1.block) (xs := F3B04M1.xs) Third.unit9) (direct Direct.TailF3B04.checked)))
theorem markedF3B04 : allMarks F3B04M2.block idsF3B04 = true := by decide +kernel
theorem paidF3B04 : Complete F3B04M2.block := indexed coveredF3B04 markedF3B04

def idsF3B05 := (((F3B05M2.xs.map position) ++ (F3B05M0.xs.map position)) ++ ((F3B05M1.xs.map position) ++ (Direct.TailF3B05.xs.map Direct.pos)))
theorem coveredF3B05 : Covers F3B05M2.block idsF3B05 := (collect (collect (fast (b := F3B05M2.block) (xs := F3B05M2.xs) Third.unit10) (fast (b := F3B05M0.block) (xs := F3B05M0.xs) Third.unit11)) (collect (fast (b := F3B05M1.block) (xs := F3B05M1.xs) Third.unit12) (direct Direct.TailF3B05.checked)))
theorem markedF3B05 : allMarks F3B05M2.block idsF3B05 = true := by decide +kernel
theorem paidF3B05 : Complete F3B05M2.block := indexed coveredF3B05 markedF3B05

def idsF3B07 := ((F3B07M2.xs.map position) ++ ((F3B07M0.xs.map position) ++ (Direct.TailF3B07.xs.map Direct.pos)))
theorem coveredF3B07 : Covers F3B07M2.block idsF3B07 := (collect (fast (b := F3B07M2.block) (xs := F3B07M2.xs) Third.unit13) (collect (fast (b := F3B07M0.block) (xs := F3B07M0.xs) Third.unit14) (direct Direct.TailF3B07.checked)))
theorem markedF3B07 : allMarks F3B07M2.block idsF3B07 = true := by decide +kernel
theorem paidF3B07 : Complete F3B07M2.block := indexed coveredF3B07 markedF3B07

def idsF3B08 := (((F3B08M2.xs.map position) ++ (F3B08M0.xs.map position)) ++ ((F3B08M1.xs.map position) ++ (Direct.TailF3B08.xs.map Direct.pos)))
theorem coveredF3B08 : Covers F3B08M2.block idsF3B08 := (collect (collect (fast (b := F3B08M2.block) (xs := F3B08M2.xs) Third.unit15) (fast (b := F3B08M0.block) (xs := F3B08M0.xs) Third.unit16)) (collect (fast (b := F3B08M1.block) (xs := F3B08M1.xs) Third.unit17) (direct Direct.TailF3B08.checked)))
theorem markedF3B08 : allMarks F3B08M2.block idsF3B08 = true := by decide +kernel
theorem paidF3B08 : Complete F3B08M2.block := indexed coveredF3B08 markedF3B08

def idsF3B09 := (((F3B09M2.xs.map position) ++ (F3B09M0.xs.map position)) ++ ((F3B09M1.xs.map position) ++ (Direct.TailF3B09.xs.map Direct.pos)))
theorem coveredF3B09 : Covers F3B09M2.block idsF3B09 := (collect (collect (fast (b := F3B09M2.block) (xs := F3B09M2.xs) Third.unit18) (fast (b := F3B09M0.block) (xs := F3B09M0.xs) Third.unit19)) (collect (fast (b := F3B09M1.block) (xs := F3B09M1.xs) Third.unit20) (direct Direct.TailF3B09.checked)))
theorem markedF3B09 : allMarks F3B09M2.block idsF3B09 = true := by decide +kernel
theorem paidF3B09 : Complete F3B09M2.block := indexed coveredF3B09 markedF3B09

def idsF3B10 := ((F3B10M2.xs.map position) ++ ((F3B10M0.xs.map position) ++ (Direct.TailF3B10.xs.map Direct.pos)))
theorem coveredF3B10 : Covers F3B10M2.block idsF3B10 := (collect (fast (b := F3B10M2.block) (xs := F3B10M2.xs) Third.unit21) (collect (fast (b := F3B10M0.block) (xs := F3B10M0.xs) Third.unit22) (direct Direct.TailF3B10.checked)))
theorem markedF3B10 : allMarks F3B10M2.block idsF3B10 = true := by decide +kernel
theorem paidF3B10 : Complete F3B10M2.block := indexed coveredF3B10 markedF3B10

def idsF3B11 := (((F3B11M2.xs.map position) ++ (F3B11M0.xs.map position)) ++ ((F3B11M1.xs.map position) ++ (Direct.TailF3B11.xs.map Direct.pos)))
theorem coveredF3B11 : Covers F3B11M2.block idsF3B11 := (collect (collect (fast (b := F3B11M2.block) (xs := F3B11M2.xs) Third.unit23) (fast (b := F3B11M0.block) (xs := F3B11M0.xs) Third.unit24)) (collect (fast (b := F3B11M1.block) (xs := F3B11M1.xs) Third.unit25) (direct Direct.TailF3B11.checked)))
theorem markedF3B11 : allMarks F3B11M2.block idsF3B11 = true := by decide +kernel
theorem paidF3B11 : Complete F3B11M2.block := indexed coveredF3B11 markedF3B11

def blocks := ((([F3B01M2.block] ++ [F3B02M2.block]) ++ ([F3B03M2.block] ++ ([F3B04M2.block] ++ [F3B05M2.block]))) ++ (([F3B07M2.block] ++ [F3B08M2.block]) ++ ([F3B09M2.block] ++ ([F3B10M2.block] ++ [F3B11M2.block]))))
theorem paid : Ready blocks := (join (join (join (chunk paidF3B01) (chunk paidF3B02)) (join (chunk paidF3B03) (join (chunk paidF3B04) (chunk paidF3B05)))) (join (join (chunk paidF3B07) (chunk paidF3B08)) (join (chunk paidF3B09) (join (chunk paidF3B10) (chunk paidF3B11)))))
#print axioms paid
end Thomson18.Whole.Factor.Permute.Vector.FullThird
