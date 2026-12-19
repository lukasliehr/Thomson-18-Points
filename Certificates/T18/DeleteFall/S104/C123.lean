import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214454 through 214469 of forest segment 104 (6 roots,
walk cost 474). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C123
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "17fe499050a021140540a00e8a89aa0550550050390000000000000000000000000000000000000000000000001bfe499050a021140540a00e8a89aa05505500407900000000000000000000000000000000000000000000000017fe499050a021140540a00e8a89a205505500407900000000000000000000000000000000000000000000000017fe499050a021140540200e8a89aa05505500407900000000000000000000000000000000000000000000000023fe499050a021140500a00e8a8caa055055005039018f2284d321638820570527396036452e0a80b23d0d118e441e489050a021140540a00e8a89aa25505500507800000000000000000000000000000000000000000000000023fe489050a021140540a00e8a89a2255055005078016e4b4063958488e08509e139430726237916c520c20358f8364890502020148540a40e8a81aa2d504c024558016e4b4063958488e08509e139430726237916c520c20358fc364890502020148540a40e8a81aa29504c034558000942a262b48e1bc503ac2c690c85004e83c6c5a4e50c73516a4890502020148440a40e8a81aa2d504c0245580141021ab79205899271b84c3a562681912b8864286183c2a09b4890502020148440a40e8a81aa29504c0345580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74890502020148540a40e8a85aa2d504c0355580"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "6499050a021140560a00e8a8daa25505500503908499050a021140560a40e8a8daa25505500502908489450a020148540a00e8a85aa2d504c031178074894502020148540a40e8a85aa2d504c0315580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7499050a021140540a00e8a8daa2550550050790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C123
