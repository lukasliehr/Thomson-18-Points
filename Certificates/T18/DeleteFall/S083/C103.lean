import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 170580 through 170580 of forest segment 83 (1 roots,
walk cost 190). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C103
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "d14814c240af0b44e38d0b829043300d784714ac453bab19986954302020140500a00e8284aa354202a8075800cd4814c244b00b84f38d0b520868300d784714ac453bb551576954302020140500a00e8284aa354202a8075080000000000000000000000000000000000000000000000023fe6954302020140500a00e8284aa354002a807580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c302020140500a00e8294aa354202a817588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C103
