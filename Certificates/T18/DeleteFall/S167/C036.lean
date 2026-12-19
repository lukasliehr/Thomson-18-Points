import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 343688 through 343688 of forest segment 167 (1 roots,
walk cost 141). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S167.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "2f138c43950048e0b5322d0960e008833a56d530cf8a1a9c0a69d430a020100500a8aa00fc0209c0455201f40000000000000000000000000000000000000000000000001ffe69d430a020100500a8aa00fc0209c0455001f4014c036088a563208a70b8cf5b402741315308129d061bce808069d430a020100500a8aa00fc0009c0455201f40000000000000000000000000000000000000000000000001ffe69d430a020100500a8aa00f40209c0455201f40000000000000000000000000000000000000000000000001ffe69d430a020100500a8aa00bc0209c0455201f401271b5eb7410a11025030d1029ab709888a601219e728eda44e69d430a020100400a8aa00fc0209c0455201f40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d430a020100500aaaa00fc0209c0455201f50"⟩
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
end Thomson18.Deletion.Images.Fall.S167.C036
