import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 412909 through 413443 of forest segment 201 (31 roots,
walk cost 844). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S201.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨12,hex% "86140102128118420e95281cd543e041a801551086954102328118400f95281cd500d4011701500876914102229110420f95281cd502c1815400aa108691010a229110420f95281cd502c1855000aa108691410a228110400f95281cd502c1011710aa108691410a228110400f95281cd102d5011710a82076914102228118400f95281cd502d5011701500886914102328118400f95281cd502d4011701500886914102228118400f95281cd502d40157010a1086910102228118420f95281cd502d40555010a108691410a029110420f95281cd1010515ab00a82086914102128118400f95281cd5010515a8015700"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨7,hex% "8695410a029110400f95281cd54055018510031886914102029110420f95281cd542c1815400aa108691010a029110420f95281cd542c1855000aa108691010a029110420f95281cd142d5855000a82086910102128118420f91281cd542d4055500548086910102028118420f95281cd542d40555010a1086954302128100400f95281cd54101301f015808"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "76954302128110400f95281cd5400f8118115008"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨8,hex% "86990102028118420f95281c5540d50580155500669d430a128100400f95281c154141301f011808769d430a128100400f95281c154141300f011c088699410a228110400f95281c5502c1011710aa108699410a029110420f81281c15014515ab04548076990102029110420f95281c15014515ab0554007699010a029110420f95281c15014515ab0550007695430a128100400f95281cd04807811c10aa20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8699010a029110420f95281c5542c1855000aa10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d4302128110400f95281c55400f8118115008"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7699410a128100400f95281c554ad4001f011808"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 31 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S201.C022
