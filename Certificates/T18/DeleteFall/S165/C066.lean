import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 339964 through 339966 of forest segment 165 (3 roots,
walk cost 1513). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S165.C066
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "ed81920505e260e28591c52bd2181c6b6922e008c8530bbc7b519050a021140520a8aba1422422a045024aa080895bcc26a183802257054729dc35a5e18280d2450c118bc05a519050a021140520a8ab81422422a245220aa080e2220b15c14f1b8064b42c62906101691ba246bcf0097f444c519050a021140520a8ab21422422a245024aa080000000000000000000000000000000000000000000000017fe519050a02114052088aba1522422a045020aa080e2220b15c14f1b8064b42c62906101691ba246bcf0097d4552119050a021140520a8aba1522422a045020aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7519050a021140520a8aba1522422a245a24a808"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6519050a021140520a8aba1522422a245224aa08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7519050a021140520a8aba1522422a24ea005228"⟩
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
end Thomson18.Deletion.Images.Fall.S165.C066
