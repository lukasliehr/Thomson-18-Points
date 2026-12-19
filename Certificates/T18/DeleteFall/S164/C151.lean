import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337585 through 337633 of forest segment 164 (8 roots,
walk cost 402). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C151
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe7190502101148520a8ab8049d0024115c145540000000000000000000000000000000000000000000000001bfe7190502101148520a8ab8049d0024115c1055402094448601c6f5396d1158174506204a783d4c1352302cc90077190502021148520a8ab1549d0083005c1048282094448601c6f5396d1158174506204a783d4c1352302e198527190502021148520a88b1549d0083005c10482810768e01899c2781246154b5b4e978c012c60a111c861bcf466719050202114852088ab1549d0083005c104828000000000000000000000000000000000000000000000001bfe3190502101148520a8ab8049d0024115c145540000000000000000000000000000000000000000000000001bfe3190502101148520a8ab8049d0024115c1055400000000000000000000000000000000000000000000000023fe3190502101148520a8ab8049d0024105c105540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "87994502120148520a8ab804b500aa844140550887994502120148520a8ab904950284115500554067190502021148520a8ab9549d0087005c10482887190502021148520a8ab9549c00af0068204818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7719050a121148520a8ab8049d00241158145540"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "77190502121148520a8ab8049d0024115c145540"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8719050a121148520a8ab9049d002c11181055408719050a121148520a8ab8049d002c1118145540"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S164.C151
