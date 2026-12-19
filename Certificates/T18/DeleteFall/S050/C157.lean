import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 104390 through 104390 of forest segment 50 (1 roots,
walk cost 71). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C157
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "e4b10d328f08bca20906b3a0d06380a7b52b288241c473816511c110020108500ac0a854c854aa84ea04aa200eb5346e01051820267952c41c6c7020f09a24129a92ac3c08b511c110020108500ac0a854c854aa84ea04aa0000d2a909330ee8bc7011161390c88282e6352b788a30440dc8a511c110020108500ac0a854c814aa84ea04aa2004f3a901715b1640834ac0641a0b49c4e1b5e051491607a848c511c110020108500ac0a8548854aa84ea04aa200e1611c3794066a13012a2b0916d3bc0229a2853983825cd816510c112020108500ac0a854c854aa84ea04aa20109629e0811b171ca65882342da74bc6e844c42a8020b09348d510c112020108500ac0a854c854aa84ea04aa001cc3ad205350223cb018626090d1541cb6a5e029c681334788d510c112020108500ac0a854c814aa84ea04aa2004f3a901715b1640834ac0641a0b49c4e1b5e051491607a7c8c510c112020108500ac0a8548854aa84ea04aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6511c112020108500ac0a854c854aa85ea04aa20"⟩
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
end Thomson18.Deletion.Images.Fall.S050.C157
