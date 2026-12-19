import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 194567 through 194710 of forest segment 95 (13 roots,
walk cost 626). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "8670a2b5312d1a0072bc306804f4298b498901c4ee094920744914102220140560a40e8289e811605aa015500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "8495450a222140540a00e8289e811210ab81950884954502222140560a40e8289e811211aa81550074954502222140540a40e8289e811211aa8155808495450a222140540a00e8289e811210aa8195888491450a223140560a00e8289a011205ab80b430"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8491410a023140560a40e8289e8116120855aa8084954702322148540a40e8289a0112015580b4307495450a223140560a00e8289a011201ab80b430"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "74910102222140560a40e8289e811615aa85550084910102223140560a40e8289e811615aa85540084954302122148540a40e8289e81161208515580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74914102222140560a40e8289e811615aa815500"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "74914102222140540a40e8289e811615aa815580"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C000
