import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 182385 through 182485 of forest segment 89 (17 roots,
walk cost 1727). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S089.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "17fe691410a221140540a00e8284aa25400aa818580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8695c10a021140540a00e8284aa254060851af808695c10a021140560a40e8284aa254060851aa80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8695c30a021140540a00e8284aa2540608512f80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8691c10a221140540a00e8284aa354058580aa888691c10a221140560a00e8284aa354058180aa887695c302120148540a40e8284aa2540608515580"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6695c10a221140540a00e8284aa35400aa818588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695c10a220140540a00e8284aa35400aa819588"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695c102220140540a40e8284aa35401aa815580"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7695c10a221140540a00e8284aa35401a5002b88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7695c10a221140540a00e8284aa35401a4002f88"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "8695c10a220140540a00e8284aa35401b5002b888695c10a221140540a00e8284aa35401ac000f88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7695c10a220140540a00e8284aa35401b4002f88"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "8695c10a220140540a00e8284aa35401bc000f88"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "7695c30a220140540a00e8284aa354002f813408"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "7695c30a220140540a00e8284aa354013c000f88"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append (single data12 hit12)))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 17 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S089.C000
