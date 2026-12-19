import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 313009 through 313156 of forest segment 152 (22 roots,
walk cost 2546). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S152.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe4990502021108560a8aa00e0a826091aa0454000000000000000000000000000000000000000000000000013fe4990502021100560a8aa40e0a826091aa0554000000000000000000000000000000000000000000000000023fe4990502021100560a8aa40e0a826091aa0454000000000000000000000000000000000000000000000000023fe4990502020100560a8aa40a0aa26095aa0554000000000000000000000000000000000000000000000000023fe4890502021100560a8aa40a0aa26095aa055400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d450a020100540a8aa00e0aa32091b8001f48"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d450a020100540a8aa00e0aa32091ba001748"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d470a021100540a8aa00e0aa320912e000748"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d470a020100540a8aa00e0aa320913c000f48"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d470a020100540a8aa00e0aa320913e000748"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "869d470a120100540a8aa00e0aa320911a001748769d470a020100540a8aa00e0aa320913a001748"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d470a120100540a8aa00e0aa320911e000748"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "769d4702120100540a8aa00e0aa320915a001748"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "869d4702120100540a8aa00e0aa320915e000748"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "869d4702120108540a8aa00e0aa3209007415608"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "74990502121108560a8aa40e0aa36095a8055400"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨2,hex% "84990502120108540a8aa00e0aa36095a805574064990502120108540a8aa40e0aa36095a8055540"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "84994502120108540a8aa40e0aa36095a8015540"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨2,hex% "84994502120100540a8aa00e0aa36095a8015f4064994502120108540a8aa00e0aa36095a8015740"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "7499450a120100540a8aa00e0aa36095a8011f40"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨1,hex% "14990502021108560a8aa40e0aa36095aa055400"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "74990502020108540a8aa40e0aa36095aa055540"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨2,hex% "74994502020108540a8aa00e0aa36095aa01574064994502020108540a8aa40e0aa36095aa015540"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append (single data17 hit17))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S152.C015
