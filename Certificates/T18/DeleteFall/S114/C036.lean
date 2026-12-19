import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 235018 through 235029 of forest segment 114 (7 roots,
walk cost 796). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S114.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "278ad20208a83398f6aa0378486195c26a2074ac0a8b39bc5269d430a120140540a00eaa00aa320101a00178818b7b871829a4280c20a0e962dee4c60a008253a1a419ba805569d430a120140540a00e2a80aa320101a0017880e618a2f4b90d0b00b2a8906818a418825a630185ee3962457669d030a120140540a00e2a80aa320101a001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d4302120140540a00eaa80aa320910f815408"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "869d430a121140540a00eaa80aa320910e000788869d430a121140540a00ea080aa320910f80aa40869d4302121140540a00eaa80aa320910f815400"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302120140540a00eaa80aa320901f815808"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d430a120140540a00ea080aa320911f80aa40"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "669d430a120140540a00eaa80aa320911a001788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S114.C036
