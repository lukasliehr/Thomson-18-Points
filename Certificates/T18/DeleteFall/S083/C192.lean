import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 171483 through 171542 of forest segment 83 (14 roots,
walk cost 1559). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C192
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "18b039107a62268cc4504a74b16e3c60353405090c813e881864918302320148500a00e8290aa35405a00155801e32b42870a208118b4994749e2b714811b00279a0a6a0894e44918102220148520a40e8290aa35404aa0155000000000000000000000000000000000000000000000000023fe4910102220148520a40e8284aa37404aa01550010d78ca11192c54171391c0219e1820a74c46a689cb600cd5604908102220148520a40e8294aa27405a80455001e343425602028a5ca21d663a62572c2433c4060e086a8cd5604908102220148520a40e8284aa27405aa0455000000000000000000000000000000000000000000000000023fe4908102220148520a40e8284aa27405a80455000000000000000000000000000000000000000000000000023fe4118102220148520a40e8290aa35405a8055500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "7491c302320148500a00e8294aa37405a00157807491c302320148500a40e8294aa37405a001558054918302320148500a40e8294aa37405a00555808695c302320148500a40e8294aa3540015815088"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7491c30a221140500a00e8294aa37405a0012f807491c30a321140500a00e8294aa37405a0010f80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7491c10a221140500a00e8294aa37405a0012f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "5491c10a221140520a40e8294aa37405a0012a88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "7491c10a320148500a00e8294aa37405a80117808491c102320148500a40e8294aa37405a801558074918102320148500a40e8294aa37405a8055580"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7491c10a221140500a00e8294aa37405a8010f88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "64918102221148520a40e8294aa37405aa055400"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "64918102220148520a40e8294aa37405aa055500"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C192
