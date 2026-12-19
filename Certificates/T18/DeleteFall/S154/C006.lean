import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 315601 through 315621 of forest segment 154 (9 roots,
walk cost 998). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S154.C006
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "23fe69d440a021100540a88200e8aa057002ac007400000000000000000000000000000000000000000000000023fe69d440a021100540a88200e8aa057002ac006500000000000000000000000000000000000000000000000023fe69d440a021100540a88200e8aa057002ac0035006d5848e030514c10f518e54188c829e3394220362972dc34fc69d410a021100540a88200e8aa057002ac007400000000000000000000000000000000000000000000000023fe69d410a021100540a88200e8aa057002ac0065016f50d8e3c4d0124050a08d5220c0362f30969205c71952918669d410a021100540a88200e8aa057002ac0035016f50d8e3c4d0124050a08d5220c0362f30969205c7194dde5b69d410a021100540a88200e8aa047002ac003500000000000000000000000000000000000000000000000023fe69d410a021100540a88200e8a2057002ac007400000000000000000000000000000000000000000000000023fe69d410a02010054028aa00e8aa0d28114102b401016384049da6895eb8114338cae4bc815c5483080d833d7d20695450a021100540a88200e8aa057002ac007400000000000000000000000000000000000000000000000023fe695450a021100540a88200e8aa057002ac00650006130af204675a2295360e28580138e3219106ad2f546de4eb68d410a021100540a88200e8aa057002ac00750"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d450a020100540a8aa00ecaa0570194100750"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "669d450a020100540a8aa00ecaa0d20114102f50769d450a020100540a8aa00ecaa0d28114102b50"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "869d450a021100540a88200ecaa0d2002ac02f50869d450a021100540a8aa00ecaa09601a0100f50"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "569d450a021100540a88200ecaa0d7002ac00750"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "769d450a021100540a8aa00ecaa0d2002e100748869d450a021100540a8aa00ecaa0d2002b402518869d450a021100540a8aa00ecaa0d2002a402558"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S154.C006
