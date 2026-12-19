import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 222669 through 222686 of forest segment 108 (7 roots,
walk cost 1546). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S108.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "22b13cd04392d53065204078b1ca41a074ac0d20caf107a607e69d4302020100500800caa9007f0a817a00178022b13cd04392d53065204078b1ca41a074ac0d20caf107a5c7e69d4302020100500800caa9007f0a81780017882092b4f16396f52082184066450a72d27819a079464107f484169d4302020100500800caa9007d2a817a0017802093b4b1731eb42844184066452b7290681de069065107a507e69d4302020100500800caa9007d2a81780017881a74acb1831e6705001106a62d278a9c0796086882331392c4169d4302020100500800caa9007d2a8178000f8820f2ac71629a9720c238024646074adca41865781a4089fa11b69d4302020100500800caa9007d2a813a001780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d430a020100500800eaa9007f2a8138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d430a020100500800eaa9007f2a813e000788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d430a020100500800eaa9007f2a813a001788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4302020100500800eaa9007f2a816a805588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d4302020100500800eaa9007f2a816a005788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d4302020100500800eaa9007f2a817a001788"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d4302020100500800eaa9007f2a8178001f88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S108.C008
