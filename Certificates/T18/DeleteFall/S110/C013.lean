import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 225955 through 225962 of forest segment 110 (3 roots,
walk cost 240). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S110.C013
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "434160a5a48f038cd0b0f1035062096c53c257261119e94c6f699c10a020140500a00e2a84aa2d5001501138808071d650a84f1c1114b1a62190f089aa195c0644e95c135528699c10a020140500a00e2a84aa0d5001501138808059dc91a84f0c0d12b5882190d105ea601c51c5693c2e4021699c10a020140500a00caa90aa2d500150113881701388a79621601a3320e94c16e29e2c008235348f419f0514699c10a020140500a00caa90aa0d500150113880000000000000000000000000000000000000000000000023fe699c102020140500a00e2a84aa2d500150113880000000000000000000000000000000000000000000000023fe699c102020140500a00caa90aa2d50015011388"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8699c102020148500a00eaa94aa2d501520017888699c102020148500a00ea294aa2d5015780a840"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699c10a020148500a00eaa94aa2d50015011388"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S110.C013
