import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 335081 through 335127 of forest segment 163 (11 roots,
walk cost 1945). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S163.C040
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "1bfe69d470202010050080ab805407007915c04554016920582281438a20e79da6394640b629818405bd0c729c08e469d470202010050080ab805407007915c0055401ab6382f3c4d02a8821a4085218e8be061016939464685bb42449d470202010050088ab85540700d0158101730"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d470202010050088ab9554070bc001c100f28"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "769d470a12010050088ab805407007911c145540769d470a12010050088ab815407007911c145440869d470202010050088ab9554070be0007200e18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d470212010050088ab815407007915c145440"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d470212010050088ab805407007915c145540"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769d470212010050088ab955407007015c100730"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d470212010050088ab81540700f9158145440"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "769d470212010050088ab90540700f9158105540769d470212010050088ab80540700f9158145540"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "769d470212010050088ab95540700d0158101730"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S163.C040
