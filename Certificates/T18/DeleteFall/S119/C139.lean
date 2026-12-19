import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245117 through 245127 of forest segment 119 (4 roots,
walk cost 1043). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C139
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1e011a2e440e908caa2316d6aa2c0082442d2e28ccf3c20b99369d430a020140540a00e228ca801e8130100b800000000000000000000000000000000000000000000000013fe69d410a023140500a00eaa8ca8096000b8009180c12b868389a08920b629e93942e48c8203171799aa820f850569d410a023140500a00e8a8ca8096000b8009180203390428d4279e0c5b629094ee11069034cf5b1488c34d185699430a023140500a00ea88ca8096000b8009180000000000000000000000000000000000000000000000023fe699430a023140500a00ea88ca8094000b800d180000000000000000000000000000000000000000000000023fe49d430a022140540a00e228ca801c8130100b900000000000000000000000000000000000000000000000023fe29d430a022140540a00ea28ca80188130100b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d430a023140540a00ea08ca809600aa400f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d430a023140540a00eaa8ca8096000b800d18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d430a023140540a00eaa8ca80960007900a18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "469d430a022140540a00eaa8ca801e8130100b90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C139
