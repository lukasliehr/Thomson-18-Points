import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 230092 through 230123 of forest segment 112 (6 roots,
walk cost 665). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C182
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1bfe69d4302120140500a00ea094aa085c05510aa4000f5342b6160488dc249d063a60572d8f18440520c46c52081069d4302120140500a00ea08caa085c05510aa400c9144a35020179dcc42da4724e50904b80cd16818f42a1482269d4302120140500a00ea084aa085c05510aa402234858a2c08f0384d418eb8a9062340c78c225a60571d680c569d4302120140500a00ea004aa085c05510aa4007141807809e9729a45958182d272846643d8e1122a035ed42369d4302120140400a00ea094aa085c05510aa4004f4aced7222380141218ac49e0b601c57a9a208d1121a45c7361d4302120140500a00ea08caa085c05510aa40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d4302120140500a00eaa9ca2085c155101520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302120140500a00ea09caa085c15510aa40"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302120140500a00eaa9c02085c155145520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "869d4302120140500a00eaa9caa085c141105508769d4302120140500a00eaa9c82085c155105520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d4302120140500a00eaa9caa007c00c115c08"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C182
