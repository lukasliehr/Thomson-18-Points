import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239273 through 239286 of forest segment 116 (8 roots,
walk cost 1349). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C199
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨19,hex% "1bfe69d410a020140540a00ea88caa0dc002a401790000000000000000000000000000000000000000000000001bfe69d410a020140540a00ea88caa0d4002a401790000000000000000000000000000000000000000000000001bfe69d410a020140540a00ea888aa0d4002a401790000000000000000000000000000000000000000000000001bfe69d410a020140540a00e888caa0dc002a4017900000000000000000000000000000000000000000000000017fe69d410a020140540a00e888caa0d4002a401790000000000000000000000000000000000000000000000001bfe69d410a020140540a00e8888aa0dc002a401790000000000000000000000000000000000000000000000001bfe69d410a020140540a00e808caa0da00aa402b900000000000000000000000000000000000000000000000017fe69d410a020140540a00e8088aa0dc00aa400f900000000000000000000000000000000000000000000000017fe69d410a020140540a00e8088aa0da00aa402b900000000000000000000000000000000000000000000000023fe69d410a020140540a00e8088aa0d800aa400f90000000000000000000000000000000000000000000000001bfe69d410a020140540a00e288caa0dc002a401790151601c913c70234a7584c88214d33c716008129d2b13b0ec5369d410a020140540a00e288caa0d4002a4017900a2245066858058e09539e7714225a4e32340c8bcd05207ed6b69d410a020140540a00e288caa094002a4017900b1509cc32c3003c6921d0d820cd0314f2044b88cae49f848b669d410a020140500a00e888caa0d4002a4017900865a4e018545831ed8a1c219ca1219e9709b0445605300002f69d410a020140500a00e808caa0dc00aa400f900613c0a9411e070a266ad8a2b9271844062de46aa268219044a69d410a020140500a00e808caa0da00aa402b900000000000000000000000000000000000000000000000023fe69d410a020140500a00e808caa0d800aa400f90050411aa5a46f038a70b0d1041066896c53c812b93119fd9c3c695410a020140540a00ea88caa0d4002a401790000000000000000000000000000000000000000000000001bfe68d410a020140500a00ea08caa0da00aa402b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d410a020140540a00ea88caa0dc002a401f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "869d410a020140540a00ea08caa0da80aa402b90769d410a020140540a00ea88caa0dd002a401790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d410a020140540a00ea08caa0da00aa402f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d410a020140540a00ea08caa0de00aa400f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "869d410a020140540a00eaa8caa0da002b900518869d410a020140540a00eaa8caa0da800b902818769d410a020140540a00ea08caa0dc00aa401f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C199
