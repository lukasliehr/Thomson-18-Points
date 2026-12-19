import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 235998 through 236002 of forest segment 115 (3 roots,
walk cost 253). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C037
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "b2b5f1541c230d844a0e1629a97160b18827790c8047030926998102020140560a40a2284aa0d5455500a8401884b970229e03b4c2894231b12e345aa7c0e512c040a1e35b86998102020140560a40a2284aa0d5445500a84010c4ba30105e669c642816a6b12e3c0207c4c8190ab509c18916998102020140560a40a2084aa0d5455500aa40103481d013da661d642aa210b14d49ca27c4c81920b03afa1b94998102020140560a40a2284aa0d5455500a840"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "76998102020140560a40eaa84aa2d54155054008"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76998102020140560a40ea284aa2d5455500a840"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "76998102020140560a40ea084aa2d5455500aa40"⟩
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
end Thomson18.Deletion.Images.Fall.S115.C037
