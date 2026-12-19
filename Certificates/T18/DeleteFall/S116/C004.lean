import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 237692 through 237706 of forest segment 116 (6 roots,
walk cost 655). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1bfe499410a121140500a00eaa88aa34095a8000f80000000000000000000000000000000000000000000000001bfe499410a120140540a00eaa88aa34015a8011780000000000000000000000000000000000000000000000001bfe499410a120140500a00eaa88aa34095a80117801a35402c59e22701e4415264b8a78b16f08d401120869bff068499410a120140500a00eaa88aa30095a801178012538e2f4408a02c4c0b4ce6a980110c88ade1825c519c12049499410a021140540a00eaa88aa34011a8000f880000000000000000000000000000000000000000000000023fe499410a021140540200eaa88aa34011a8000f88000000000000000000000000000000000000000000000001bfe499410a021140500a00eaa88aa34095a8010f80000000000000000000000000000000000000000000000001bfe499410a021140500a00eaa88aa34095a8000f880a938a2c32c2a0406f2390d6988203148805eb88cae49fc7066499410a021140500a00eaa88aa34091a8000f880cd4a081114ec7ae0a70e20094e3820c47b9315344b601c6cd0499410a021140500a00eaa88aa34081a8000f8810650daf4b8470308b0c4b01018a6988f5c510095c919f29863489410a121140540200eaa88aa34095a8000f801634382c69624801e251d2649cae5b2230bc405220469922c68489410a121140500a00eaa88aa34095a8000f801a35402c59e22701e4415264b8a78b16f08d401120869b3d449489410a120140500a00eaa88aa34095a80117800000000000000000000000000000000000000000000000017fe489410a021140500a00eaa88aa34095a8010f80000000000000000000000000000000000000000000000001bfe489410a021140500a00eaa88aa34095a8000f88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "84994102120148540a00eaa88aa34095a8015780"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7499410a120148540a00eaa88aa34095a8011780"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7499410a120140540a00eaa88aa34095a8011f80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7499410a121140540a00eaa88aa34095a8010f80"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7499410a021140540a00eaa88aa34095a8010f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "84990102021148560a40eaa88aa34095aa055400"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C004
