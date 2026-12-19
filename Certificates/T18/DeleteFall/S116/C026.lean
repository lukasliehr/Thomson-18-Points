import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 237945 through 238140 of forest segment 116 (26 roots,
walk cost 1369). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C026
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "23fe691410a021140540200eaa08aa34021ac000f800000000000000000000000000000000000000000000000023fe691410a021140540200caa88aa34021ac000f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d4302120140540a00eaa88aa340915e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨7,hex% "8691410a021140540a00eaa8caa340258580aa8886914102120148540a00eaa8caa34025a8015780849d4302120148540a40eaa880a3409155845420749d4302120148540a00eaa88aa3409142805588849d4302120148540a00eaa880a3409157845420849d4302120148540a00eaa888a3409157805420849d4302120148540a00eaa88aa3409007815608"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "7695410a021140540a00eaa8caa34021a4002f887695410a021140540a00eaa8caa34021a5002b887695410a021140540a00eaa8caa34020aa818588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6695410a021140540a00eaa8caa34021ac000f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "7695410a020140540a00eaa8caa34021bc000f887695410a020140540a00eaa8caa34021b4002f888695410a020140540a00eaa8caa34021b5002b88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨7,hex% "7695430a021140540a00ea08caa340212f80aa407695430a020140540a00eaa8caa340202f8134088695430a021140560a00ea08caa340212b80aa4086954302020140540a00eaa8caa340212b81550886954302020140540a00eaa8caa340202b8175088695430a020140540a00eaa8caa340202b8135087695410a020140540a00eaa8caa34021b8001f88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8695430a021140540a00eaa8caa340212d000b88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7695430a021140540a00eaa8caa340212c000f88"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "8695430a020140540a00eaa8caa340213d000b887695430a021140540a00eaa8caa340212e000788"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 26 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C026
