import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 208196 through 208481 of forest segment 101 (12 roots,
walk cost 943). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C137
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "17fe691450a021140560a00e8a842a228158080aa880000000000000000000000000000000000000000000000023fe691450a021140560a00a8a842a228148180aa880000000000000000000000000000000000000000000000023fe691450a021140560a00a8a802a328148180aa880000000000000000000000000000000000000000000000023fe691450a021140560a00a0a842a328148180aa88000000000000000000000000000000000000000000000001bfe299450a021140560a00e8a802a328158080aa880000000000000000000000000000000000000000000000013fe299410a021140560a00e8a842a328158080aa880000000000000000000000000000000000000000000000023fe299410a021140560a00e8a8428328118180aa88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "849d4702120148540a40e8a802a2680155829130849d4702120148540a40e8a802a2681155828130849d4702120148540a00e8a802a3689142805588849d470a120148540a00e8a802a2281117868130849d4702120140540a00e8a802a368914a005788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491450a021140560a40e8a802a26815aa82a130"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "86990502021140560a40e8a842a32815aa85540084954702120148540a40e8a802a268115582a13084954702120140540a00e8a802a268115f82a1307495450a021140540a00e8a802a26811af82a130"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7699450a021140560a40e8a842a328158080aa88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6699450a021140560a00e8a842a328158180aa88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C137
