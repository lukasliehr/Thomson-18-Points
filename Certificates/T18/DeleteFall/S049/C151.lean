import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 102154 through 102252 of forest segment 49 (12 roots,
walk cost 766). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S049.C151
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "16a2bc081c0910b0cd49dc2429c121a301b0457a5603b40b03d7198112021108520a40a054555278010e002c18000000000000000000000000000000000000000000000001bfe7198112021108520a40a054555274010e005c18000000000000000000000000000000000000000000000001bfe7198112021108520a40a054555274010e0058180000000000000000000000000000000000000000000000023fe7198112021108520a40a054555270010e006c100254344b1b00649e0e245ea11424729803bcc880d6d8a41684e7198112021008520a40a054555278010e003c18000000000000000000000000000000000000000000000001bfe7198102021108520a40a854555274010e005c18209785805894889da6195c43c5e12b569820c41006a730624197198102021108520a40a854555274010e005c08164509c1681838a5e829e06384ad5a62f310401c10e62af442e7198102021108520a40a854555274010e005418000000000000000000000000000000000000000000000001bfe7198102021108520a40a8545552740106005c180c58bc490282b3c18e221a3799c40950a608f180c0d4afb094b7198102021108520a40a8545552740106005c0804d01a0b7b107484657289103563829823a50e204b133e3c8807198102021108520a40a854555270010e007c100000000000000000000000000000000000000000000000023fe7198102021108520a40a854555270010e005c10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "77198112021108520ac0a854555278012e00341887198112021108520ac0a85455526a00ac110e0887198112021108520ac0a85455526a00a4112e0887198112020108520ac0a85455527c010f001c18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77198112021108520ac0a854555278010e003c18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77198112021108520ac0a854555270010e007c18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77198112021108520ac0a854555274010e005c18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "87198112121108520ac0a854555270011c007818"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "77198112021108520ac0a85455522104aa115610"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "87198112021108520ac0a8545552780116003a1887198112021108520ac0a854555278011e00381887198112021108520ac0a85455522904aa111610"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S049.C151
