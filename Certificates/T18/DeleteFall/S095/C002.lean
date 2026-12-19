import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 194716 through 194730 of forest segment 95 (4 roots,
walk cost 1106). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S095.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "10648e0c5b4ae23c070a851034c8531627c49049dc119457503491410a223140540a00e8289a0116018b80b0300000000000000000000000000000000000000000000000023fe491410a223140540a00e8289a0116018980b030003585d133d2c428823b4b06014d121e649c6b096047477c5a8491410a221140540a00e8289e81160581002b8810648e2b530ad238070bc50680464298b7c49049dc119457d03491410a221140540a00e8289a0116018b80b4300000000000000000000000000000000000000000000000023fe491410a221140540a00e8289a0116018b80b0300000000000000000000000000000000000000000000000023fe411410a203140540a40e8289e011605aa0034300000000000000000000000000000000000000000000000023fe411410a201140540a40e8289c011605aa007430"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "5491410a223140560a40e8289e011605aa803430"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5491410a223140560a40e8289c011605aa807430"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "5491410a223140560a00e8289a011605ab80b430"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7491410a223140560a00e8289e8116158100ab88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S095.C002
