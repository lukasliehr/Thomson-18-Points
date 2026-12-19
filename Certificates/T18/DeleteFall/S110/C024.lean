import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 226046 through 226050 of forest segment 110 (3 roots,
walk cost 916). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S110.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1bfe69dc10a021140500a00eaa94aa0d4000c100f88000000000000000000000000000000000000000000000001bfe69dc10a021140500a00eaa90aa0d4000c100f88000000000000000000000000000000000000000000000001bfe69dc10a021140500a00eaa84aa0d4000c100f8802662140110e572df16a603204a71bccd139304280b8b12a48269dc10a021140500a00e2a84aa0d4000c100f880e303cad71902806244ad4c29dcb600411a62a6920833dc245b69dc10a021140500a00e2a84aa054010c100f881e8691704c46e03027114ca53228799a05c0811392329c6692669dc10a021140500a00e2a84aa054010c100b881e812c908a5c368181394ca5b229395c0540611350f2185c52669dc10a021140500a00e2a84aa054010c100788000000000000000000000000000000000000000000000001bfe69dc10a021140500a00caa94aa0d4000c100f88000000000000000000000000000000000000000000000001bfe69dc10a021140500a00caa94aa054010c1007880477152008cc863d706aa24090cf19ca26a209701515b29fc5f69dc10a021140500a00caa90aa0d4000c100f880c77922c2b42e040681292b699e853002092115b8a349f4c82d69dc10a021140500a00caa90aa054010c100f8816a805cc2b49103c4919d0643ccd53230204405a46571f19d4b69dc10a021140500a00caa90aa054010c100b881021b4a7705207920b53226094eb708834c580699f0523f057169dc10a021140500a00caa90aa054010c100788000000000000000000000000000000000000000000000001bfe29dc10a021140500a00eaa94aa0d4000c100f88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769dc10a021140500a00eaa94aa0d4010c100f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669dc10a021140500a00eaa94aa0d4010d100b88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869dc10a020140500a00eaa94820d4011f905520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S110.C024
