import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 274452 through 274643 of forest segment 134 (14 roots,
walk cost 155). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S134.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "1e91acd021d48704026959103227185c98214d12de43175d08f499410a021150540200c8a89a814295a5002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨13,hex% "849d4302120150540a00caa8da8102901f815808849d4302020150540a00caa8da81029178001f88749d430a020150540a00caa8da8102913c000f88749d430a020150540a00caa89a81429138001f88749d4302020150540a00caa89a8142902f817408749d430a020150540a00caa89a8142902f813408849d4302020150540a00caa89a8142902b817508849d430a020150540a00caa89a8142902b8135084499410a021150540a00caa89a814295a5002b888499410a021150540a00caa89a814295ac000f888499410a021150560a00caa89a814295a8010b887499410a021150540a00caa89a814295a8010f8884990102120158560a40caa89a814295a8055500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "849d4302120150540a00caa8da8102915a001788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S134.C000
