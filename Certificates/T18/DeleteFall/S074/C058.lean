import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 152143 through 152147 of forest segment 74 (4 roots,
walk cost 607). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S074.C058
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "901394c0b4111bd2b29d06440ce5308d284401c4ef5a4f607461d4502020140520a40970145432a80aa8155001482c06e6bd9159c82484064394c5a4f11c0c0795a41065050561d4502020140520a40970105432a80aa81550000d4c0c813871230a70ad4f4380a818417b08d29d2b1c685c4961d4502020140420a40d70145462a80aa8155000cd20e254b0ee4082a7820b684688280459d3163dc6289d61b561d4502020140420a40d70145462a80aa8055001a27952761a01881c34114b3a5e58ac0168d8a7089041aafcb761d4502020140420a40570145462a80aa815500050238cc4347103c2b3a8a9440ce5308202c6d0bd3129ea991361d4402020140420a40d70145462a80aa815500000000000000000000000000000000000000000000000001ffe6154502020140520a40970145462a80aa81550006f0b54813811240ab4b0c741a0a7088d1b00129e2b7a409d506154502020140420a40d70145462a80aa8155000000000000000000000000000000000000000000000000023fe6154502020140420a40d70145462a80aa8055000000000000000000000000000000000000000000000000023fe41d4502020140520a40970145432a80aa815500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "661d4502020140520a40d70145472a81aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "861d0502021140520a00d30145472a81ab81d440861d450a021140520a40d70145472081aa805510861d450a021140520a40d70145470081aa845510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S074.C058
