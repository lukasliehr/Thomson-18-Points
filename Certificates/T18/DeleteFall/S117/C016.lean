import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239638 through 239641 of forest segment 117 (4 roots,
walk cost 794). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "60519c81242f2c0915b5872190d1046f5300e3962b4c24380b69d4302020140500a00eaa8caa09500550043980cd0bc6770a208118a2a56849dcb8142410191199aa7a0e145369d4302020140500a00eaa84aa095005500439806e430a2381a48a60a79961394704b82433d626a22c0285542769d4302020140440a00eaa8caa0940055100b9022c68cf04bd4e59881288088b1487c0e9581a6195c2204e098969d4302020140440a00eaa8caa0900055100b900000000000000000000000000000000000000000000000013fe69d4302020140440a00eaa84aa0940055100b901cb5150f341b162482184074299149e0f3340b71464104c815d69d4302020140440a00ea88caa0940055100b900c26120e3b47102c2a2a12f4340c53cc4089711b93029dc648469c4302020140500a00eaa8caa0950055004398"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302020140540a00eaa8caa0b50055004398"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302020140540a00eaa8caa0b40055004b98"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669d4302020140540a00eaa8caa0b40055100b98"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d4302020140540a00eaa8caa0b48055100b90"⟩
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
end Thomson18.Deletion.Images.Fall.S117.C016
