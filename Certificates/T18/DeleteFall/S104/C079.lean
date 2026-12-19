import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 213438 through 213451 of forest segment 104 (4 roots,
walk cost 524). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C079
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "128799706a9c238c24030b1031e9589aa8c0ee090c828d0b81569d4702120140540a00e8a88aa003c05c100a180c138e2d4304502c9053d2e69040628c30adf1415c981dc681b69d4702120140540a00e8888aa003c05c100a18165609f16c0ca0a40821c6e629a05be283104980c2e397e608669d4702120140540a00e0a8ca8003c05c100a1814428a2c32c290406f438ed698820315140c2b7c0ae49ea6c5f69d4702120140540a00e0a88aa003c05c100a18102491d053c670342c32cb10314d3104b7c5030b93029d4184669d4702120140540200e8a88aa003c05c100a180000000000000000000000000000000000000000000000023fe69d4702120140540200e8888aa003c05c100a18102491d053c670342c32cb10314d3104b7c5030b93029da38fe69d4702120140540200e0a88aa003c05c100a180ab224e0185468b60e621e23942430e09709a88bd60531f008269d4702100140540a00e8a88aa003c05c100a180000000000000000000000000000000000000000000000023fe69d4702100140540200e8a88aa003c05c100a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4702020140540a00e8a8caa0be000f800c18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d4702120140540a00e8a8caa007c05c114808"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669d4702120140540a00e8a8caa003c15c100a18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d4702120140540a00e8a8ca8007c15c120520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C079
