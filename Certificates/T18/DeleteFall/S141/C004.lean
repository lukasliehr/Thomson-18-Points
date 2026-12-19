import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 289889 through 289899 of forest segment 141 (5 roots,
walk cost 445). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S141.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "187099318396d2a0820286f62c0a4452269a0e3942478f51c1e495c10a022150540a00dba00580c810a0300fa00000000000000000000000000000000000000000000000023fe495c10a022150540a00dba00580c810a03007a008e6a140184e56256f89a021849079cad339224456053206586495c10a022150540a00dba00500ca10a03007a00000000000000000000000000000000000000000000000013fe495411a022150540a00dba00580c810a0300f800000000000000000000000000000000000000000000000023fe495411a022150540a00db200580c810a0300f800cb680aa49e2308a0c711e8494237920c58151689063ba4fa80495411a020150540a00dba00580c810a0300f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7495c11a022150540a00dba805a0ca10a0300ba08495c11a022150540a00d92805f0ca10a034a840"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495c11a022150540a00dba80580ca10a0300fa0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "6495c11a022150540a00dba81580c81014300fa08495c11a022150540a00dba81480c81014302fa0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S141.C004
