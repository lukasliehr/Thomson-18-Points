import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229873 through 229877 of forest segment 112 (5 roots,
walk cost 465). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C094
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe69d430a020140500a00ea098aa09c00aa401f800e27ac06605a8726238114528de74adc13222c0089053518c6d699430a020140500a00ea09ca809c00aa401f80169219f16c18a28c2801c4e629a05a6288104e3bcc128c0286b699430a020140500a00ea098aa09c00aa401f801b07014c1ac912bcc83a422440cf8b14d110653a5600b86fc3c699430a020140500a00ea098aa09c00aa401790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d430a020140500a00ea09caa09c00aa401f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d430a020140500a00ea09caa09f00aa400790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "869d430a020140500a00eaa9c0209fc454040528769d430a020140500a00eaa9c0209fc454200528769d430a020140500a00ea09caa09d00aa401790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C094
