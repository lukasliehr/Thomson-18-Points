import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228339 through 228363 of forest segment 111 (7 roots,
walk cost 665). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe6994102020148500a404a898aa0d50155802a400000000000000000000000000000000000000000000000013fe6894102020140500a40ea09ca82d5015580aa4020d2a00b485d178883618ea444e980d805b82279486537631b76194102020148500a404a898aa2d50155802a40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "76994102020148500a40ea89caa2d50155802a40"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76994102020148500a40ea09caa2d5015580aa40"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8699410a020148520a40eaa9c822d501150055208699410a020148500a00eaa9caa2d5001501138866994102020148500a40eaa9caa2c1015580aa10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7699410a020148500a00eaa9c0a2d50117845420"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7699410a020148500a00eaa9c022d50117845520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C030
