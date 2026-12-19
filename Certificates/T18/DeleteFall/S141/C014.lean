import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 290027 through 290030 of forest segment 141 (4 roots,
walk cost 493). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S141.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe495c11a023150140a00c1283582542440500fa022023070725aa3ac453202f8b00b4b8c8508e323da50c00c458495c11a023150140a00c1283582542440500f8004c6a0c0185275396f8162408c867c0a74b90d10171530fec4a495c11a023150140a00c1283582542440500ba00000000000000000000000000000000000000000000000023fe491c11a023150140a00c1283582542440500f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495c11a023150540a00c92835a2542440500ba07495c11a023150540a00c9283482542440502fa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c11a023150540a00c9283582542440500fa0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495c11a023150540a00c92835c25424405007a0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S141.C014
