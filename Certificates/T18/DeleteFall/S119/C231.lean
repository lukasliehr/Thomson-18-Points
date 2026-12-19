import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245619 through 245628 of forest segment 119 (9 roots,
walk cost 1173). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C231
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "2285a5801342f340ee5148389904535e3740a71040b4b2231c04990102023140560a40e2a8ca80d504540102900000000000000000000000000000000000000000000000023fe4990102021148560a40e228ca8255055400a8402285a5801342f340ee5148389904535e3740a71040b4b2229c04990102021140560a40eaa8ca80d504540102900f16242419546835e8589c081ca133c697122853162683054184890102023148560a40e228da8255055400a8401e56860b1b011338e92090a436267a980204a780d62725da55a4890102023148560a40e2289a8255055400a84006152dc83a4cf2c0911300d2190d009cf53169396238043fc394890102022148560a40e2a85a805505550540300000000000000000000000000000000000000000000000023fe4890102022148560a40e2a85a8055055405c0100000000000000000000000000000000000000000000000023fe4890102022148560a40e2a85a805505540540300000000000000000000000000000000000000000000000023fe4890102022148560a40e2a84a8055055405c0300a2511ec3ad111c0093382d419a20314f225638b8f0096a99724890102022148560a40e2a81a805505550540300000000000000000000000000000000000000000000000023fe4890102022148560a40e2a81a805505540540302067214402c313bda928983444cf2854d238f01b0024af054184890102021148560a40ea28da8255055400a8400000000000000000000000000000000000000000000000023fe4890102021148560a40e228da8255055400a8401e48890d3300e1c1692854779a28628a12340b1c0ee1272c8394810102023148560a40ea28da8255055400a8401101b42a59180889c7499e53c0257256c1c482029e66a3cac804810102022148560a40eaa85a8055055505c0100d14240b5120579dc1609a3824e508d8b73cd142802235da55a4810102021148560a40ea28da8255055400a840"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "74990102023140560a40eaa8da82d5055401029084990102023140540a00eaa8da82550554050790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "84990102023148540a00eaa8da82d5055401078074990102023140540a00eaa8da82d50554010790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "74990102022148540a00eaa8da82d50554010788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "64990102023148560a40ea28da82d5055400a840"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "74990102023148560a40ea08da82d5055400aa4074990102023148560a40ea88da82d50554002a40"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "64890102022148560a40eaa85a80d5055505c030"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C231
