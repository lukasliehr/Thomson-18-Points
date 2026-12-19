import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 180454 through 180456 of forest segment 88 (3 roots,
walk cost 482). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S088.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "12552d1121d866bc011b850600c23a5cf8b54882c61215c45c0499450a221140540a00e8280a82609585002a881870bdd14b4c802c441a8b0601cd544c25a2090906579d1ddbf499450a221140540a00e8280a82609525002a880000000000000000000000000000000000000000000000017fe499450a221140540a00e8280a826094a5002a880000000000000000000000000000000000000000000000013fe499450a221140540a00e8280a826091a5002a88204498510816343cee615aa644c408d2079cae1410d5aa4e5a6499450a221140540a00a8280aa26091a1802a880000000000000000000000000000000000000000000000013fe499450a221140440a00e8280aa26095a1802a800000000000000000000000000000000000000000000000013fe499450a221140440a00e8280aa26091a1802a881c232e2953c6d220a70303068151409cb6188f29d3008f3ae41099450a221140540a00a8280aa36015a1802a80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8499450a221140540a00e8280aa360958500ab888499450a221140540a00e8280aa36095a5002b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8499450a221140540a00e8280aa36095a5802a88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S088.C002
