import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 127081 through 127745 of forest segment 62 (31 roots,
walk cost 1175). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S062.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1ffe69d410a023140500800e00f55402a0644112b800000000000000000000000000000000000000000000000023fe69d0302120148540800a00f15432a01548005c80000000000000000000000000000000000000000000000023fe61d4302120148540800a00f15432a01548005c80000000000000000000000000000000000000000000000023fe49d430a020140500800e00f550368803c000f880000000000000000000000000000000000000000000000023fe491410a023140560000e00f55422a068411aa800c81c5454ac8c0344e0bcf0700443214d5c031625e519f1292b491410a021140540840e00f55422a068411aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302120148540840a00f55432a81548005c8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨8,hex% "7699410a023140560840e00f55402a064415aa80749d430a020140540800e00f55436a813c000f88849d430a021140540800e00f55422a012f868510849d430a021140540800a00f55436a812e8005c88499410a021140540800e00f55436a85a4002f888499410a021140540800e00f55436a85ac000f8874990102021140560840e00f55436a85aa85540084990102120148540840e00f55436a85a8055580"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "869d430a122140540800e00f55402a0644111f80869d430a022140540800e00f55402a0644113f80869d430a023140540800e00f55402a0644112f80869d410a023140560800e00f55402a064411ab80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨7,hex% "869dc30a022140540800e00f55412a013c000f88869dc10a023140540800e00f55412a01ac000f888699c102122148540840e00f55412a05a801558086998102122148540840e00f55412a05a8055580849d430a122140540800e00f55402a06c4111f80849d410a023140560840e00f55402a06c411aa807499410a023140560840e00f55402a06c415aa80"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "749d430a023140540800e00f55422a0684112f80749d430a023140560800e00f55422a0684112b80849d410a023140560800e00f55422a068411ab80849d410a023140560840e00f55422a068411aa806499410a023140560840e00f55422a068415aa80"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "849d430a123140540800e00f55422a0684110f80849d430a022140540800e00f55422a0684113f80"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "749d430a122140540800e00f55422a0684111f80"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "749d4302122148540840e00f55422a0684115580849d4302122140540800e00f55422a0684115f80"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "86990102122148540840e00f55432a05a8055580"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 31 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S062.C010
