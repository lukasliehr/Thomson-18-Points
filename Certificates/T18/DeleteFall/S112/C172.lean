import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 230063 through 230066 of forest segment 112 (2 roots,
walk cost 319). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C172
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "6c2b846381a48aa095a1e13942e4c0662096c7a22d02a06c1169d430a120140500a00ea08caa005c01d10aa4016102143110e5331d16c1e92082519a2d039274298b83d07c2269d430a120140500a00ea08caa001c01d10aa400a70bc82401c66ae2a62603285c938cc412e088b40c7abe086b69d430a120140100a00ea08caa005c01d10aa400000000000000000000000000000000000000000000000023fe69d430a120140100a00e808caa005c01d10aa400000000000000000000000000000000000000000000000023fe69d430a120140100a00e208caa005c01d10aa4014521d2008ccb641af8a1c21988129d11689c983d405b04d124695430a120140100a00ea08caa005c01d10aa400000000000000000000000000000000000000000000000023fe68d430a120140100a00ea08caa005c01d10aa40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d4302120140500a00eaa9caa005c11d115008"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d430a120140500a00ea09caa005c11d10aa40"⟩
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
end Thomson18.Deletion.Images.Fall.S112.C172
