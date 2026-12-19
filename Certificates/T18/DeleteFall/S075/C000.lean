import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 153663 through 153726 of forest segment 75 (19 roots,
walk cost 643). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "841d4702120148540a00d70145422a8681115780841d470a120140540a00d70145422a8681111f80841d470a121140540a00d70145422a8681110f80841d470a021140540a00d70145422a8681112f80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8415450a021140540a00d70145422a86a111af808415450a021140560a40d70145422a86a111aa80741d0702120148540a40d70145422a86811155c0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "84154702120148540a40d70145422a86a111558084154702120148540a00d70145422a86a11157808415470a120148540a00d70145422a86a11117808415470a120140540a00d70145422a86a1111f80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "861d430a121140540a00d70145432a82a0210f80861d430a021140540a00d70145432a82a0212f8074150702120148540a40d70145422a86a11155c0"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "861d0302120148540a40d70145432a82a02155c0861d4302120148540a00d70145432a82a0215780861d430a120140540a00d70145432a82a0211f80"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "661d0502021148560a40d30145432a81aa01d440"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "661d0502020148560a40d70145432a81aa015540"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 19 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S075.C000
