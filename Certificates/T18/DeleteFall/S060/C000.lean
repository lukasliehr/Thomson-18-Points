import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 122899 through 123026 of forest segment 60 (18 roots,
walk cost 1300). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S060.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "2572860110eb345b0621e93102f28d0e00927829ab8b3bb86369d4702120140540800e00f05432a01580017880ee694021850662a2f5a6042849079c66126287016c534fe46b495450a021140540800e00f45426a02a4112b80145036305bc8e1a4463a02c6b1487017130864824e50be0e031495440a023140560000e00f45426a02a410ab80000000000000000000000000000000000000000000000001bfe495440a023140520800e00f45426a02a410ab800a03ae2d730c40a8491bd106804b629c6205e98a0653c1a4c3c29d4702120140540800e00f45432a01580017880000000000000000000000000000000000000000000000013fe29d0702120140540800e00f45432a014a8055800000000000000000000000000000000000000000000000023fe29d0702120140540800e00f45432a014a805480"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "869d4702122140540800e00f45432a001f815808869d4702022140540800e00f45432a0178001f88869d4702022140540800e00f45432a016a805588869d470a022140540800e00f45432a013a801588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d470a122140540800e00f45432a011a801588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "169d4702122140540800e00f45432a014a805588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4702122140540800e00f45432a015a801588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d4702122140540800e00f45432a015a001788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "7495450a023140560800e00f45426a02a411ab808491450a023140560800e00f45426a02a415ab807491450a023140560840e00f45426a02a415aa80"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨5,hex% "74954702122148540840e00f45426a02a411558084954702122140540800e00f45426a02a4115f807495470a122140540800e00f45426a02a4111f808495470a022140540800e00f45426a02a4113f808495450a023140540800e00f45426a02a411af80"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "84990502122148560840e00f45436a05a805550084990502123148560840e00f45436a05a8055400"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 18 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S060.C000
