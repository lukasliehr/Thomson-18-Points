import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 152046 through 152059 of forest segment 74 (4 roots,
walk cost 422). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S074.C049
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "292b44f440f13300b5106e429807188382d277882d8956683d61d8702120148400a40d70145442a8001c055481af581ca81223608c8484e54ae0d89dec1902502906139d54af61d8702120148400a40d70145442a8001c055080000000000000000000000000000000000000000000000023fe61d8302120148400a40d70145442a8001c055080000000000000000000000000000000000000000000000023fe6198702120148400a40d70145442a8101c055080000000000000000000000000000000000000000000000023fe6198702120148400a40d70145442a8001c05508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "861d8702120148500a40d70145452a8141c05508861d8702120148500a40d7014545288155c01510861d8702120148500a40d70145452a80558140c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "761d8702120148500a40d70145452a8101c05548"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S074.C049
