import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 206319 through 206343 of forest segment 100 (6 roots,
walk cost 203). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C265
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "10a3adaf83926094440307102d8a689d04c5e83102538e2b45969dc708120140500a00e8a908200d00552017900090a985218671360e445eb114243340e80d0a62d277c67bc3e69dc708120140500a00e0a948200d005520179020b7a8c849e2e61444680614c5e819e0e5b14d3102500b9681369dc702120140500a00e8a908208d00552017901f1728c849e0d59444600618262f40cee5b14d310250086ec7969dc702120140500a00e8a908208d001520179022851d8e7b60b49444184068a56c5350f3c1c03106510409c4769dc702120140500a00e0a940208d0055201790000000000000000000000000000000000000000000000001ffe69dc702120140500a00e0a848208d0055201790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869dc702120140500a00e8a94aa02d4148101590669dc70a120140500a00e8a948208d0055201790769dc702120140500a00e8a94aa08d0150101790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "869dc702120140500a00e8a94a20a5c015205510869dc702100140500a00e8894aa0ad412a401590769dc702120140500a00e8a94aa02d0148101790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C265
