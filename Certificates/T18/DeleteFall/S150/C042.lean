import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 309080 through 309081 of forest segment 150 (2 roots,
walk cost 406). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S150.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1bfe69dc70a020100500a0aa00f4aa097000740061821159dc96bd8a31461110088454d5a5e8601c7308a3205e100e69dc70a020100500a0aa00f4aa01f00074006180030a14b49045399ed73230080a32098d5b8e642a097c790c7369dc70a020100500a0aa00f4a801f00074006180c16104801cad5b94f8a6031848643ce5131514b80d82fb541769dc70a020100500a0aa00f48a01f00074006180000000000000000000000000000000000000000000000017fe69dc70a020100500a0aa00f42a01f0007400618004128a6584674a20e7b62c094641016e3990c6c12f547dc04a69dc70a020100500a0aa00e4aa01f0007400618000000000000000000000000000000000000000000000001bfe69dc70a020100500a0aa00b4aa01f0007400618000000000000000000000000000000000000000000000001bfe69dc70a020100500a0a800f4aa01f00074006180000000000000000000000000000000000000000000000017fe69dc70a02010050020aa00f4a201f000750152802032868208a75b1d07b62909065118ee0310f4adaa8c25207569dc70a020000500a0aa00f4aa01f0007400618"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769dc70a02010050028aa00f4a209f0007501528"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769dc70a020100500a8aa00f4aa09f0007400618"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S150.C042
