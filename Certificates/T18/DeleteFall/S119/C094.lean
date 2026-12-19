import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 244954 through 244955 of forest segment 119 (2 roots,
walk cost 331). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C094
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "17fe699410a023140540a00e208ca80d600aa400b900000000000000000000000000000000000000000000000017fe699410a023140540a00e208ca80d480aa400b9016033c6a61205885c26a0e93a5c51ae2c0082f429a434031514699410a023140540a00e208ca80d480aa400b800000000000000000000000000000000000000000000000023fe699410a023140540a00e208ca80d480aa400a900000000000000000000000000000000000000000000000023fe68d410a023140540a00e208ca805600aa400b900000000000000000000000000000000000000000000000023fe68d410a023140540200e208ca805680aa400b900000000000000000000000000000000000000000000000023fe499410a023140540a00e208ca80d480aa400b900000000000000000000000000000000000000000000000023fe299410a023140540a00ea08ca80d480aa400b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "169d410a023140540a00ea08ca80d680aa400b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d410a023140540a00ea08ca80d600aa400f90"⟩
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
end Thomson18.Deletion.Images.Fall.S119.C094
