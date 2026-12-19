import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 230138 through 230140 of forest segment 112 (2 roots,
walk cost 426). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C184
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe69d430a120140500a00eaa9ca2003c01c100a18000000000000000000000000000000000000000000000001bfe69d430a120140500a00eaa98aa003c01c100a180a60a140110eb641af8a5c31988129d0d139308a80b7b046c2a69d430a120140500a00caa9ca2003c01c100a180a60a140110eb641af8a5c31988129d0d139308a80b7b04582a69d430a120140500a00caa98aa003c01c100a181097b04e89e0350161218ad5a5ec038a78454208d0d21b4f0e369d430a120140500a00caa98a2003c01c100a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d430a120140500a00eaa9caa003c11c100a18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d430a120140500a00ea09caa007c11c10aa40"⟩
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
end Thomson18.Deletion.Images.Fall.S112.C184
