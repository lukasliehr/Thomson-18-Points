import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 290276 through 290312 of forest segment 141 (14 roots,
walk cost 1670). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S141.C039
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "13fe495411a022050540a00dba03600161014300f800000000000000000000000000000000000000000000000023fe495411a022050540a00dba03200161014300f800000000000000000000000000000000000000000000000023fe495411a022050540a00db203600161014300f800000000000000000000000000000000000000000000000023fe495411a020150540a00dba03280140025300b900000000000000000000000000000000000000000000000023fe495411a020150540a00dba0328005c028102438"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495c11a022150540a00dba8368005c028102538"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c11a022150540a00dba8368005c028300538"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8495c11a022150540a00dba8368015c0251024288495c11a022150540a00dba8368015c005102438"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6495c11a022150540a00dba83680148025300b90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "8495c11a022150540a00dba8360007c0281034388495c11a022150540a00dba8368007c0281024388495c11a022150540a00dba83600148035300b90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7495c11a022150540a00dba8360007c028301438"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "8495c11a022150540a00dba83600169014300b908495c11a022150540a00dba83600121014302f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "6495c11a022150540a00dba83600161014300f90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "6495c11a022150540a00dba83680168024300b90"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "8495c11a022150540a00dba83680160024300f90"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S141.C039
