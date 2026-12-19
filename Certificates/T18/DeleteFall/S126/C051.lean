import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 259674 through 259707 of forest segment 126 (5 roots,
walk cost 443). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S126.C051
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "14d0ad00208a733d9072623090c3815d1135074ac0a7b0c944a6954302120140540a00f2a84a800fc1580205200e4185e94384a040b15998d219aa0046862e222c1e971c82c1b6954302120140540a00f2a84a800ec1581205201ca5bc2c69a25811201a04749dd15b1f02880a418616922e90f6954302120140540a00f2a84a800ec1580205201c65b4707aa25610e00a0494b17171dea008b0419a1190b30276954302120140540a00f2a84a800dc1581205202086bc2c59a27709201a8854c5c77b1622c10a00466691248446954302120140540a00f2a84a8007c158120520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "86954302120140540a00faa8caa00bc158100a1886954302120140540a00f828caa087c15414a84086954302120140540a00faa8ca8087c154120520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76954302120140540a00faa8ca800fc158120520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "76954302120140540a00faa88a800fc158160520"⟩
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
end Thomson18.Deletion.Images.Fall.S126.C051
