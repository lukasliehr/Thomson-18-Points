import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103772 through 103772 of forest segment 50 (1 roots,
walk cost 143). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C087
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "12171d6050a28641af194c44988f29dab8a1c11006a831384787118112020108520ac0a85495427c0402a11d0010b3c40a1c04f0b8cd49584729062060c1c5e5101693b5368757118112020108520ac0a05495427c0602a11d000000000000000000000000000000000000000000000000023fe7118112020108520ac0a05495427c0402a11d001061860c71de2481446acb10352b1b0453c550091e871916c447118112020108520a40a85495427c0602a11d001061860c71de2481446acb10352b1b0453c550091e8719164443118112020108520ac0a85495427c0602a11d000000000000000000000000000000000000000000000000023fe3118112020108520ac0a85495427c0602811d001053822a791c3689814acd0681693944c1c5e18290623aea0e83118112020108520ac0a85495427c0402a11d001061860c71de2481446acb10352b1b0453c550091e87196b0fa3118112020108520ac0a85495027c0602a11d00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118112120108520ac0a85495427c0602a11d10"⟩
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
end Thomson18.Deletion.Images.Fall.S050.C087
