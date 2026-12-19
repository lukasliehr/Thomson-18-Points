import T18.VectorBlocks
import T18.VectorIndependent
import T18.DirectJobs.TailF3B06
import T18.DirectJobs.TailF4B37
import T18.DirectJobs.TailF5B22

noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Mixed
open Queue
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 65536

def idsF3B06 := (F3B06M2.xs.map position ++ (F3B06M0.xs.map position ++ (F3B06M1.xs.map position ++ (Direct.TailF3B06.xs.map Direct.pos))))
theorem hasF3B06 : Covers Direct.TailF3B06.b idsF3B06 := (collect (fast (b := F3B06M2.block) (xs := F3B06M2.xs) Independent.unit0) (collect (fast (b := F3B06M0.block) (xs := F3B06M0.xs) Independent.unit1) (collect (fast (b := F3B06M1.block) (xs := F3B06M1.xs) Independent.unit2) (direct Direct.TailF3B06.checked))))
theorem marksF3B06 : allMarks Direct.TailF3B06.b idsF3B06 = true := by decide +kernel
theorem completeF3B06 : Complete Direct.TailF3B06.b := indexed hasF3B06 marksF3B06
#print axioms completeF3B06

def idsF4B37 := (F4B37M2.xs.map position ++ (F4B37M0.xs.map position ++ (F4B37M1.xs.map position ++ (Direct.TailF4B37.xs.map Direct.pos))))
theorem hasF4B37 : Covers Direct.TailF4B37.b idsF4B37 := (collect (fast (b := F4B37M2.block) (xs := F4B37M2.xs) Independent.unit3) (collect (fast (b := F4B37M0.block) (xs := F4B37M0.xs) Independent.unit4) (collect (fast (b := F4B37M1.block) (xs := F4B37M1.xs) Independent.unit5) (direct Direct.TailF4B37.checked))))
theorem marksF4B37 : allMarks Direct.TailF4B37.b idsF4B37 = true := by decide +kernel
theorem completeF4B37 : Complete Direct.TailF4B37.b := indexed hasF4B37 marksF4B37
#print axioms completeF4B37

def idsF5B22 := (F5B22M2.xs.map position ++ (F5B22M0.xs.map position ++ (F5B22M1.xs.map position ++ (Direct.TailF5B22.xs.map Direct.pos))))
theorem hasF5B22 : Covers Direct.TailF5B22.b idsF5B22 := (collect (fast (b := F5B22M2.block) (xs := F5B22M2.xs) Independent.unit6) (collect (fast (b := F5B22M0.block) (xs := F5B22M0.xs) Independent.unit7) (collect (fast (b := F5B22M1.block) (xs := F5B22M1.xs) Independent.unit8) (direct Direct.TailF5B22.checked))))
theorem marksF5B22 : allMarks Direct.TailF5B22.b idsF5B22 = true := by decide +kernel
theorem completeF5B22 : Complete Direct.TailF5B22.b := indexed hasF5B22 marksF5B22
#print axioms completeF5B22

def blocks := [Direct.TailF3B06.b,Direct.TailF4B37.b,Direct.TailF5B22.b]

theorem ready : Ready blocks :=
  join (chunk completeF3B06) (join (chunk completeF4B37) (chunk completeF5B22))

def closed := Direct.Small.blocks ++ blocks

theorem full : Ready closed := join original ready

abbrev Left := Remaining closed initialKeys

theorem five (h : Left) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 :=
  discharge full initialDone h hc

#print axioms full
#print axioms five
end Thomson18.Whole.Factor.Permute.Vector.Mixed
