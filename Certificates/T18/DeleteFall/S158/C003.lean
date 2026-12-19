import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 323689 through 323693 of forest segment 158 (5 roots,
walk cost 363). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S158.C003
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "23fe491811a122100540a82a00e9c12d40015410a480000000000000000000000000000000000000000000000013fe491411a122100540a8aa00edc02d40015410a480000000000000000000000000000000000000000000000013fe491411a122100540a8aa00edc02d40015401a480000000000000000000000000000000000000000000000017fe491411a022100540a8aa00edc02d40015411a480c18a0a90284b3c1af60dc47988128d0a638f16804982ccb04c4914112122100540a8aa00edc02d40015411a4812e019a78a202785451ac8c5a4f0680458a98e2046833cdc1114914112102100540a8aa00edc02d40015411a481512098672de58050049c6d81d2b035511944c43c2e311a91954914112022100540a8aa00edc02d40015411a48"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8491c112122100540a8aa00edc12d4015e0007488491c112122100540a8aa00edc12d4015a401548"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491c112122100540a8aa00edc12d4015c000f48"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6491c11a122100540a8aa00edc12d40015411a48"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7491c11a122108540a8aa00edc12d40017411208"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S158.C003
