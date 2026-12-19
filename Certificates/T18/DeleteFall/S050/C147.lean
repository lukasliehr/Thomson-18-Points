import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 104233 through 104253 of forest segment 50 (4 roots,
walk cost 202). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C147
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "11789613358e3c083424aa819e8525a010ceb0948e6460848c711c11a021100520ac0a854905075004290aa201ab130ea400d04bcae09071020c48ba0c3ada92882f1aa12488711c11a0211005208c0a8549542604402a0aa901ab130ea400d04bcae09071020c48ba0c3ada92882f1aa12088711c11a0211005208c0a0549542604602a0aa901e65b46713010244ae0a54832224729e11019029dab1a566473711c112021100520ac02854955221014294aa1003120de769a00609655250e825a059ca31058a23dc68a2a608f711411a021100520ac0a854954260460220aa9010a6ac641380f3413109d852190a785d02c447031ab1a43c5b1711411a021100520ac02854955221004294aa101885b8641400f3362a09d252a90e345e40c047031ab1a73048d711411a021100520ac028549542604602a0aa901ab130ea400d04bcae09071020c48ba0c3ada92882f1aa11c88711411a0211005208c0a8549542604602a0aa901ab130ea400d04bcae09071020c48ba0c3ada92882f1a9c419e711411a0211005208c0a8541542604602a0aa901714a1c1029f0198ac110ed8212d0122a7b826288e362df0c8c710c11a021100520ac0a854955221004294aa102266286502c5043cee0a5a48a0c40bd4e11cb0601a91aec8457610c11a021100520ac0a854955221014294aa100f1805856a4065a08e1a9e283c245b4e251a28614607274348e511c11a021100520ac0a854d54221004294aa101e65346c12c10244ae0a127322247314f0881029dab1a74dc57511c11a021100520a80a854d54221014294aa1003120de769a00609655250e825a059ca31058a23dc68a2a5c8f311c11a021100520ac0a854954260460220aa90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8711c11a021100520ac0a8549542a14602a4aa106711c11a021100520ac0a854d55221014294aa107711c11a021100520ac0a854d05275014290aa20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "4711c11a021100520ac0a8549542e04602a0aa90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S050.C147
