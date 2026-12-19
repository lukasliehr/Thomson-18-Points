import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 146016 through 146046 of forest segment 71 (6 roots,
walk cost 756). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S071.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "23fe615430a022140500a00d70101432a02a8210f800000000000000000000000000000000000000000000000023fe615430a020140540a00d70101432a02a8210f80000000000000000000000000000000000000000000000001ffe615410a023140540a00d70141422a06a8212b80000000000000000000000000000000000000000000000001ffe615410a023140540a00d70101432a06a8212b800000000000000000000000000000000000000000000000017fe415430a022140540a00d70141432a06a8210f800000000000000000000000000000000000000000000000013fe415430a022140540a00d70101432a06a8210f800000000000000000000000000000000000000000000000023fe415430a022140500a00d70141432a06a0210f80126396231110a7adcc805a068ce5090c88a5f07298b10278184415430a020140540a00d70141432a06a8210f800000000000000000000000000000000000000000000000023fe415430a020140540a00d70141432a06a8010f800000000000000000000000000000000000000000000000023fe415430a020140540a00d70141432a06a0210f800000000000000000000000000000000000000000000000023fe415430a020140540a00d70141432a0628210f80000000000000000000000000000000000000000000000001ffe215410a023140540a00d70141432a06a8212b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7615410a023140560a00d70141432a06a821ab8084150302122148560a40d70141432a06a8315540"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8615430a023140560a00d70141432a06a8212b808615410a023140540a00d70141432a06a821af80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8615430a023140540a00d70141432a06a8212f80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "1615430a022140540a00d70141432a06a8213f80"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S071.C006
