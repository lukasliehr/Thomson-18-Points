import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 196620 through 196646 of forest segment 96 (8 roots,
walk cost 819). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S096.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "cb7b924028283c1b128983219ee2860a6a0f11b0024ad108814110112223140560a40e8289e001c15aa0554000000000000000000000000000000000000000000000000023fe4110112223040560a40e8289e001c15aa0554000000000000000000000000000000000000000000000000017fe4110112221140560a40e8289e011c15aa0554000000000000000000000000000000000000000000000000023fe4110112221140560a40e8289e011815aa05540002283e23230ab328e90390d6bdc202906204a74ad9088e46d554110112221140560a40e8289e011415aa0554001ea634a3111063add1486002062573cd01a4e86a98b100a51524110112221140560a40e8289e001c15aa0554000000000000000000000000000000000000000000000000023fe4110112203140560a40e8289e001c15aa055400"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495411a023140560a40e8289e001c121851aa808491411a023140560a40e8289e001c121855aa80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64910112223140560a40e8289e011c15aa855400"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64910112222140560a40e8289e011c15aa855500"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "74914112222140560a40e8289e011c15aa815500"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "8491411a223140560a40e8289c011c15aa80503074914112222140540a40e8289e011c15aa815580"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8491411a223140560a40e8289c011c05aa807030"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S096.C000
