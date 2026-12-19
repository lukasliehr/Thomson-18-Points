import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 213171 through 213172 of forest segment 104 (2 roots,
walk cost 590). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C031
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "23fe69d450a021140540a00e0a8ca8092000b9028180000000000000000000000000000000000000000000000023fe69d450a021140540a00e0a88aa092000b9028180000000000000000000000000000000000000000000000023fe69d450a021140440a00e8a88aa092000b90281822a585a92bcd0130071a08e8a140699f060889584677151799b69d450a021140440a00e8a88aa052000b90281802533c6a5918080a276a1c929dc11a56c0088f829a68a3da62169d450a021140440a00e0a88aa052000b9028182268344f38d207058a411658bd877142448d700094d3224b27269d440a021140540a00e0a88aa052000b90281814b30dd1640ef124050a08d6290d02e113092f205c71951519b695450a021140540a00e0a8ca80d2000b902818000000000000000000000000000000000000000000000001bfe695450a021140440a00e8a88aa0d2000b90281820c7ac4e6808389509384ca3c5ec5c1c0214613250d1282ca7249d450a021140540a00e0a8ca8052000b9028180000000000000000000000000000000000000000000000023fe29d450a021140540a00e8a88aa092000b9028180000000000000000000000000000000000000000000000023fe29d450a021140540a00e828ca8052000b9028180000000000000000000000000000000000000000000000023fe29d440a021140540a00e8a88aa052000b9028182007a5a35888e8a8e1414cc3c5e86816670ca11258a24109a7609d450a021140540a00e8a8ca8052000b902818"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d450a021140540a00e8a8caa0d2002b802518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "469d450a021140540a00e8a8caa0d2000f902818"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C031
