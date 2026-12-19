import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 334949 through 335019 of forest segment 163 (13 roots,
walk cost 913). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S163.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe69d470a02010050088ab00540708e0455400f301a16200f138f1340aa5a4834198a8bc64139272840b8360f82b69d470a02010050088ab00540708e0455400e30111485a0389c37920b51586814e9684837c5601190a733b5c7269d470a02010050080ab81540708e0454400b3006e311e1400e26962b62a09285b038c8202d2f33a286298a41f69d470a02010050080ab80540708e0455400e300000000000000000000000000000000000000000000000023fe69d470a02010050080aa81540708e0454400b30"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "769d470a02110050088ab9054070970055400730769d470a02110050088ab9054070960055400f30869d470202010050088ab9554070170174100730869d470202010050088ab9054070179174105540869d470202010050088ab8054070179174145540869d470a02010050088ab9054070179134105540869d470a02010050088ab9054070159135105540"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d470202010050088ab95540701e0170100f30"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d470a02010050088ab81540709e0454400f30"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d470a02010050088ab81540709f0454400730"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d470a02010050088ab80540709e0455400f30"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "769d470a02010050088ab80540709d0455401730769d470a02010050088ab80540709f0455400730"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S163.C036
