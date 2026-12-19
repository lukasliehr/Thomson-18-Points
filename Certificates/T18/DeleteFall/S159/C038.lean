import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 327285 through 327302 of forest segment 159 (6 roots,
walk cost 512). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S159.C038
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1ffe7858112020140420a0aa855d410d50455050108000000000000000000000000000000000000000000000001bfe711c112021108520a0aa854d41225014214a8102076386a2180b13d110a5a5244ce0bd0c1160a02da71a60310c711c112021108520a0aa854d41025014214a810"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8711811a021148520a0aa855d41255044011521887958112020148520a0aa855d410d50455050108"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6711811a021148520a0aa855d41205055214a810"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7711c11a021148520a0aa855d41225014214a8108711811a021148520a0aa855d412750142115008"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7711811a021148520a0aa855d412740150110a18"⟩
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
end Thomson18.Deletion.Images.Fall.S159.C038
