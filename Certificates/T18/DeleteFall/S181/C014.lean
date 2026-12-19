import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 371349 through 371432 of forest segment 181 (12 roots,
walk cost 1264). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S181.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "2519a8485c5892037b167394696882f5b00e418905443c881691c10a029140420e01e9505542c0808110aa080000000000000000000000000000000000000000000000023fe691c10a029140400e01e9505542c0808110aa080000000000000000000000000000000000000000000000023fe691c10a029140400e01e950554280808110aa080000000000000000000000000000000000000000000000023fe691c10a029140400e01e94151028280a820ab1006e7b0284b451040aa21967419f0538245b00228e2969c2b919691c10a028100400e01e951954054008b1195000000000000000000000000000000000000000000000000023fe691c10a028100400e01e951954054008b1191000000000000000000000000000000000000000000000000023fe691c10a028100400601e951954054008b1195000000000000000000000000000000000000000000000000023fe681c10a029140400e01e950d542c0808110aa080000000000000000000000000000000000000000000000023fe681c10a029140400e01e941d002c280aa20ab000000000000000000000000000000000000000000000000023fe681c10a029140400e01e9419102c280a820ab00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8691c10a029140420e01e951d442c0802a20ab10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7691c10a029140420e01e951d042c080aa20ab10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7691c10a029140420e01e951d542c0808310aa08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7691c10a029140400e01e951d142c280a820ab10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8691c10a029140400e01e951d442c2802a20ab10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7691c10a029140400e01e951d042c280aa20ab10"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "8695c10a029140400e01e951d54054008b1185088691c10a029140400e01e951d542c2808310aa08"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "6695c10a028140400e01e951d54054008b119508"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "7695c10a029140420e01e951d540540183100a187695c10a029140420e01e951d44054018b102a20"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7695c10a028140400e01e951d540550083119508"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S181.C014
