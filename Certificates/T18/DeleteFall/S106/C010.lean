import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 217435 through 217438 of forest segment 106 (3 roots,
walk cost 526). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S106.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1bfe4990502022148560a40e0a89a814211aa0555000000000000000000000000000000000000000000000000017fe4990502022148560240e0a89a814211aa0455000000000000000000000000000000000000000000000000023fe4894502022148560240e0a89a814214aa015500000000000000000000000000000000000000000000000001bfe4190502022148560a40e0a89a8142152a055500000000000000000000000000000000000000000000000001bfe0990502022148560240e8a89a814215aa0455001e26348850d6080626395c929e2173d2b03064135503214918e0990502022148560240e8a89a814211aa04550008c38a0a4ad111b4062b82f434023414c5a5e41c4ee097ab8660990502022148540a40e8a89a814211aa0455800000000000000000000000000000000000000000000000023fe0890502022148560240e8a89a814215aa0455000000000000000000000000000000000000000000000000023fe0190502022148560240e8a89a8142152a055500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74990502022148560a40e8a89a814215aa055500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64990502022148540a40e8a89a814215aa055580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64994502022148560a40e8a89a814215aa015500"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S106.C010
