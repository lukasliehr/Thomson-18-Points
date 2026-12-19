import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215071 through 215079 of forest segment 105 (5 roots,
walk cost 411). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S105.C003
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe49d450a020140540a00e8a89a801541859205201692c0444018169a2a71de32b8233a62482c467b00d42a0783849d440a020140540a00e8a89a8055419582052012b33407409818162a791c329c61726048ad8f3080a4347a824499450a020140540a00e8a89a801541951285200c8605d05c4ed124051a88f5300d43d62341312046771734d0f499450a020140540a00e8a89a801541911285201847a44e682303a8c1415634a1ec5c42670ce51400d228ea9c4499450a020140540200e8a89a80154195128520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d450a020140540a00e8a89a80554195928520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "749d4502020140540a40e8a8daa0d54055814088749d450a020140540a00e8a89a00554195929520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "849d4502020140540a40e8a8da80d54155820520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "849d4502020140540a40e8a8daa0d54155010188"⟩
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
end Thomson18.Deletion.Images.Fall.S105.C003
