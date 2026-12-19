import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 352040 through 352082 of forest segment 171 (9 roots,
walk cost 581). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S171.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1022b12e79e01881641994d3a56c038a16c5427907041aa44576158302228150400e01d7014a825401284057081c9030f07aa2468cc24142b4b1713b80a80da5120c40bc0981f6158302228150400e01d7010a83540128405708000000000000000000000000000000000000000000000001bfe6158302228150400e01d6014a82540168405f000225a5c883cca880ac690673ad4d191e87300928830898291a56158302228150000e01d6014a82540168405f000ab6a1e0204664b15181dc220da179a053b8488ad20532d24846158302028150400e01d7014a835401284057080a13bc91635665092303910601c252d27285e88b48680c370cc6158302028110400e01d7014a835401284057080e24ac3173da860cc4028b06014b49dc27a225090d068cb25956148302228150400e01d7010a8354012840570802782da3008882bcd17258a23cc3685c0122053a58a8aebb8384158302228150400e01d7014a8354012840570804c3ade4181418a20e499a5395a40c1c9199e2031714284c825415410a229140400e01d7014a83540640312b001a902cef72a2460cc2414304818b89dca80da5120c40bf3d41e2158302228150400e01d7014a83540128405708000000000000000000000000000000000000000000000001ffe2158302228150000e01d7014a8354012a4057400225a5c883cca880ac690673ad4d191e8730092883089828da52158302228150000e01d6014a83540168405f000ab6a1e0204664b15181dc220da179a053b8488ad2053194d112158302028150400e01d7014a835401284057080000000000000000000000000000000000000000000000023fe2148302228150000e01d7014a83540168405f00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7415410a229150400e01d7014a8254064831af006415410a229150420e01d7014a8254064831ab00"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "74154302328150400e01d7014a82540648315f008415410a228150400e01d7014a8254064831bf00"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "7615410a229150420e01d7014a8354064021ab007415410a229150400e01d7014a8354064031af006415410a229150420e01d7014a8354064031ab00"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76158302228150400e01d7014a83540168405f08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "86158302228150400e01d7014a8354012a405748"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S171.C010
