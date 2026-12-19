import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 230013 through 230015 of forest segment 112 (2 roots,
walk cost 512). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C156
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1bfe69d0302020140500a00eaa98aa0b50055804298000000000000000000000000000000000000000000000001bfe69d0302020140500a00eaa98aa0b500558002980a4329001856763db072622090c329d2e1350f8c1605314a04869d0302020140500a00caa98aa0b500558042980000000000000000000000000000000000000000000000023fe69d0302020140500a00caa98aa0b500558042880000000000000000000000000000000000000000000000023fe69d0302020140500a00caa94aa0b500558002981856894402c31340ef72503418837c54d104a78300e4af0182b69d0302020100500a00eaa98aa0b500558042980000000000000000000000000000000000000000000000023fe69d0302020100500a00eaa98aa0b50055800298"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302020140500a00eaa9caa0b48055100b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302020140500a00eaa9caa0b50055804298"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C156
