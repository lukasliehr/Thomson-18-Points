import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 340393 through 340438 of forest segment 166 (10 roots,
walk cost 315). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C100
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1bfe5190502101148520a8aaa149d0024115814d4400000000000000000000000000000000000000000000000023fe5190502101148520a8aaa149d0024105c14d400000000000000000000000000000000000000000000000001bfe5190502101148520a8aaa049d0024115c14d500000000000000000000000000000000000000000000000001bfe5190502101148520a8aaa049d0024115c14d4400000000000000000000000000000000000000000000000023fe5190502101148520a8aa8149d0024105c14d440"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "7519050a121148520a8aaa149d0024115814d44085994502120148520a8aaa14b5002a814114d44085994502120148520a8abb04950284115500554085190502021148520a8abb549a008700b0203c1885190502021148520a8abb049d002aa15e004828"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7519050a121148520a8aba149d00241158145440"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "65190502121148520a8aba149d0024115c14544075190502121148520a8aaa049d0024115c14d54065190502121148520a8aaa149d0024115c14d4407519050a121148520a8aba049d00241158145540"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S166.C100
