import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 230748 through 230748 of forest segment 112 (1 roots,
walk cost 538). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C229
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "17fe4994102120140500a40eaa9d082d401558454200000000000000000000000000000000000000000000000017fe4894102120140500a40eaa9d0a2d401558454000000000000000000000000000000000000000000000000017fe4894102120140500a40eaa9d0a2d401548454000616a6062ac8c0444e3bd0a334447a1407046c5a62581d2e04b4894102120140500a40eaa9d082d401558454201d01a02b615a4881e251d263c0b14ad830b840521e4698f8d8f4894102120140500a40eaa9d082d4015584540020c2244d719e1881632a1473c52b640a17080a1bc8d418735414894102120140500a40eaa9d0825401558454200000000000000000000000000000000000000000000000017fe4894102120140500a40eaa9d022d401558454200e06b1e532829138712410b209a67b80a4062b60ca74c3945614894102120140500a40eaa9d0225401558454200000000000000000000000000000000000000000000000023fe4890102120140500a40eaa9d082d401558454200ec021517adc468cc22a430601693c14d13a251a0c40be5dd204094102120148500a00eaa9d022d40155845420207888860950c7adca68d207c4e51a0c40a60c5344e581894ea4094102120140500a40eaa9d0a2d401558454001238a0c40144d5396f61e017848640ca78b84d5320902dc18d84094102120140500a40eaa9d082d40155845420127888860950d831eb70d4079ca3418818a60c5344e581890ea4094102120140500a40eaa9d022d40155845420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64994102120148500a40eaa9d0a2d40155845420"⟩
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
end Thomson18.Deletion.Images.Fall.S112.C229
