import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 290033 through 290036 of forest segment 141 (3 roots,
walk cost 540). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S141.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "2959a20110ea715ec6a203684a7191e88092e3280b8b21540b495c11a023150540a00d020348254244a4027a02022280f8a163624e53342e5c58011d2e328a323d100b4da84a495c11a023150540a00d020348254244a4027800000000000000000000000000000000000000000000000023fe415c11a023150540a00d020350254244a4007a002959a20110ea715ec6a203684a7191e88092e3280b8b1e3c46415c11a023150540a00d020348254244a4027a01e22240e89e035a0c55302d5a62c008e37194523d100b6c2d07415c11a023150540a00d020348254244a402780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495c11a023150540a00d020348254264a402fa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c11a023150540a00d020358254264a400fa0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495c11a023150540a00d02035c254264a4007a0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S141.C016
