import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 235564 through 235755 of forest segment 115 (20 roots,
walk cost 1330). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8691c10a021140540a00eaa84aa34025a8010f888691c10a121140540a00eaa84aa34025a8010f807691c10a120140540a00eaa84aa34025a8011f808691c10a120148540a00eaa84aa34025a80117808691c102120148540a00eaa84aa34025a8015780869d4302120148540a00eaa84aa3201007815608"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨6,hex% "8695c10a021140540a00eaa84aa34021a4002f888695c10a021140540a00eaa84aa34021a5002b888695c10a021140540a00eaa84aa34020aa8185888691c10a021140540a00eaa84aa340258580aa888691c10a021140540a00eaa84aa34025a4002f888691c10a021140540a00eaa84aa34025ac000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695c10a021140540a00eaa84aa34021ac000f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8695c10a020140540a00eaa84aa34021b4002f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8695c10a020140540a00eaa84aa34021b8001f887695c10a020140540a00eaa84aa34021bc000f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "8695c302020140540a00eaa84aa340202f8174087695c30a020140540a00eaa84aa340202f813408"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c30a021140540a00eaa84aa340212c000f88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "8695c30a021140540a00eaa84aa340212e000788"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 20 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S115.C008
