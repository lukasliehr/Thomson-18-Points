import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 335021 through 335077 of forest segment 163 (22 roots,
walk cost 1647). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S163.C038
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "ce19621688e0411ea4ae0c684b05804419d31719ea621a981169d470a02010050080ab90540701f00554007300ce19621688e0411ea4ae0c684b05804419d31719ea6224e83069d470a02010050080ab90540701f0055400720"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d470a02010050088ab90540709c0055401f30"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d470a02010050088ab90540709f0055400730"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d470a02010050088ab90540709d0055401730"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "769d470202010050088ab8154070b50454405730769d470a02010050088ab95540709d0007201618769d470a02010050088ab95540709c000f201c18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d470202010050088ab8154070bd0454401730"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "769d470202010050088ab8054070bc0455401f30769d470202010050088ab8054070bd0455401730769d470202010050088ab8054070b50455405730"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "769d470202010050088ab9054070bc0055401f30869d470202010050088ab9054070bd0055401730869d470202010050088ab9054070b50055405730769d470202010050088ab8054070be0455400f30"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "869d470202010050088ab9554070b50056100728769d470202010050088ab9554070b50052101728769d470202010050088ab9054070be0055400f30"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "769d470202010050088ab9554070b4005a101728"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "769d470202010050088ab9554070bc0017201a18869d470202010050088ab9554070b4005c100f28869d470202010050088ab9554070b4005e100728"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "869d470202010050088ab9554070bd0016100728"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S163.C038
