import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205937 through 205939 of forest segment 100 (2 roots,
walk cost 246). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C214
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "12e19e0d4444f0a8c402cac53510600468adc5091e938daf86b29dc50a021140500a00e8a94a80d2002b8005180000000000000000000000000000000000000000000000023fe29dc50a021140500a00e8a94a80d0002b8005181913914e6bd101ac06114298214c5c4cd025e4138e3094d905a29dc50a021140500a00e8a94a80c2002b80251814f29db05c4ce0a4440206c5320868171309c97902538c178d429dc50a021140500a00e8a94a80c2002b8025100000000000000000000000000000000000000000000000017fe29dc50a021140500a00e8a94a80c2002a8025180000000000000000000000000000000000000000000000023fe29dc50a021140500a00e8294a80d2002b80051818d58d108bd4e21c06288295b148845e9034c419dc20955d91829dc50a021140500a00e8294a80c2002b8025180000000000000000000000000000000000000000000000017fe29dc50a021140500200e8a94aa0c2002b80251816c51cd18392d414441840f62c0a4422f49dcd3106510532c6b29dc40a021140500a00e8a94a80d2002b8025180000000000000000000000000000000000000000000000023fe29dc40a021140500a00e8a94a80d2002b8021180000000000000000000000000000000000000000000000023fe29dc40a021140500a00e8a94a80d2002b80051816c51cd18392d414441840f62c0a4422f49dcd310651060ed1129dc40a021140500a00e8294a80d2002b8025181913914e6bd101ac06114298214c5c4cd025e4138e30978192d29d450a021140500a00e8a94a80c2002b8025181913914e6bd101ac06114298214c5c4cd025e4138e309781d2d295c50a021140500a00e8a94a80c2002b802518"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869dc50a021140500a00e8a94aa0d2002b900518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669dc50a021140500a00e8a94aa0d2002b802518"⟩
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
end Thomson18.Deletion.Images.Fall.S100.C214
