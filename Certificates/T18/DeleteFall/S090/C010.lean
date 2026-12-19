import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 184577 through 184586 of forest segment 90 (7 roots,
walk cost 385). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S090.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1453a20e6bd2b21861030510354c589114b9e681ca120c7c111495410a220140500a00e828caa35401b80007880000000000000000000000000000000000000000000000023fe495410a220140500a00e828caa35400b80007880000000000000000000000000000000000000000000000023fe495410a220140500a00e828caa35001b8000788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8495410a220140540a00e828caa35411b0003f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "1495410a220140540a00e828caa35411bc000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "8495430a221140560a00e828c0a354112b84542084954302221140560a00e828caa354112b8154007495430a220140540a00e828caa354102b8135088495430a221140540a00e828caa354102b8125088495410a220140540a00e828caa35411b8001f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S090.C010
