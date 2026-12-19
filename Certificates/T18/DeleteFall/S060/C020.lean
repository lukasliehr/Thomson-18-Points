import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 123130 through 123143 of forest segment 60 (3 roots,
walk cost 265). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S060.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe49d450a023140540800a00f45426a008a8101c802903d0689d4e1346c29170581c8310298354c188a78bc505b649d450a023140540000a00f45426a012a8005c80000000000000000000000000000000000000000000000023fe49d450a023140500800a00f45426a012a8005c820b401d178c2c328e42a5a26456d0a20613ca7191404bb981a949d450a023140500800a00f45426a00aa8101c820159df1298686b98a11009645a6395e4021ca589238065499e49d440a023140540800a00f45426a00aa8101c80000000000000000000000000000000000000000000000023fe49d410a023140540800a00f45426a012a8005c80000000000000000000000000000000000000000000000023fe49d410a023140540800a00f45426a00aa8101c804043983591e581a2151d2d29d2e035630bc46429912401405b09d450a023140540800a00f45436a00aa8101c80000000000000000000000000000000000000000000000023fe09d450a023140540800a00f45426a00aa8101c8"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d4502022140560840e00f45436a01aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "849d450a023140540800a00f45436a01ae8005c8449d450a023140540800a00f45436a01aa8105c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S060.C020
