import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 172021 through 172029 of forest segment 83 (4 roots,
walk cost 337). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S083.C238
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "18b1b9308a9a5310e00a04f5b00e4c60a688a7419e1190ba01e495c708320140500a00e8290aa370001a0017880000000000000000000000000000000000000000000000023fe495c702320140500a00e8290aa37001120017880000000000000000000000000000000000000000000000023fe495c702220140500a00e82942a27001580017880000000000000000000000000000000000000000000000023fe495c700220140500a00e8290aa3700158001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495c702320140500a00e8294aa370014a8055886495c70a320140500a00e8294aa370011a001788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495c702320140500a00e8294aa370015a801588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6495c702320140500a00e8294aa370015a001788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S083.C238
