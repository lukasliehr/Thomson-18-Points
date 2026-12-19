import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 90608 through 90608 of forest segment 44 (1 roots,
walk cost 53). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C040
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "20b1388d1b0110bcca414e9444ce62a0400c251356f3a77b04d7898112020108520a40a85515522a858200aa080000000000000000000000000000000000000000000000023fe7898112020108520a40a85515522a858000aa08001625e868a23811653a8ce49da05bca2730612190a845ee52a7898112020108520a40a85515522a848200aa0818703d4e13471240ab41829419cc5448d00e0229d2b0bcbc8d07898112020108520a40a05515522a858200aa081aa58cf0488ce4022c2902f2b008891f059da9189ca09b541c37898112020108520a40885515522a858200aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77998112020108520a40a8555552aa858200aa08"⟩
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
end Thomson18.Deletion.Images.Fall.S044.C040
