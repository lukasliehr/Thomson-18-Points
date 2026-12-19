import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 46872 through 47042 of forest segment 22 (7 roots,
walk cost 751). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S022.C011
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe69d4302120118500a8020074aa05500528015c800569c641242e345507b1683106878825501c7831ab4c7e1c4869d4302120118500a00a007c2a15500528015c80000000000000000000000000000000000000000000000023fe69d4302120118500a00a0074aa15500528015c80000000000000000000000000000000000000000000000023fe29d4302120118500a8020074aa15500528015c8"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4302120110500a80a007caa155015e0007c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "869d4302120118500a80a007caa15501568005c8769d4302120118500a80a007caa15501528015c8869d4302120118500a80a007c0a1550157c45420869d4302120118500a80a007caa1550007c15608"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8691410a021110520a80a007caa3550581c0aa88869d4302120118500ac0a007c0a1550155c45420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S022.C011
