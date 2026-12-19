import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 81436 through 81451 of forest segment 39 (5 roots,
walk cost 482). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S039.C011
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe5190702221100520a40a85541526825d4002a80000000000000000000000000000000000000000000000001bfe5190502321108520a40a85541526824f0003c0820640c4d5b94449621780ec2c46a601693bc30321cd209f24221190502321108520a40a85541526824f0003c080000000000000000000000000000000000000000000000023fe1190502321008520a40a85541526824f0003c0810c78d44300e25b60e0a625095e4340ed1452b031c81a9ed8d01190502301108520a40a85541526824f0003c08124134d05c54e2a02379c0c53068701698984d3c08f2856dd031190502121108520a40a85541526824f0003c08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "75190702221100520a40a85541536825f4012a80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "75190502321108520a40a85541536824f0013c08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "85190502221108520a40a855415368255e04a80885190502321108520a40a85541536824e8015c0875190502321108520a40a85541536824e0017c08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S039.C011
