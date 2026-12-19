import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 184607 through 184808 of forest segment 90 (27 roots,
walk cost 481). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S090.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "74954302320140540a00e828caa354114a80558884954302320140540a00e828caa354114b80550884954302320140540a00e828caa354110b8155088495430a220140540a00e828caa3541138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨6,hex% "8695450a221140540a00e828caa35001a4002f888695450a221140540a00e828caa35001a5002b8876954302120148540a40e828caa25006285155808695410a021140560a40e828caa250062851aa808695430a221140540a00e828caa2500628112f8074954302320148540a40e828c0a3541155845420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨9,hex% "86910102221140560a40e828caa35405aa85540086954302120148540a40e828caa25406085155808695430a021140540a00e828caa2540608512f808695410a021140540a00e828caa254060851af808695410a021140560a40e828caa254060851aa8076954702320140540a00e828caa350014a80558886954702220140540a00e828caa3500178001f888695470a220140540a00e828caa350013c000f887695450a221140540a00e828caa35001ac000f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨8,hex% "8695410a221140560a00e828caa35400aa8181888691410a221140540a00e828caa354058580aa888691410a221140540a00e828caa354058500ab888691410a221140540a00e828caa35405ac000f888691410a221140560a00e828caa354058180aa8886914102220140540a40e828caa35405aa81558086914102220140560a40e828caa35405aa81550086914102221140560a40e828caa35405aa815400"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 27 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S090.C014
