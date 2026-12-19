import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 213151 through 213155 of forest segment 104 (3 roots,
walk cost 884). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C025
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1bfe69d450a020140540a00e0a8ca80d28114102b8010b5393121da6605e201470600ae49e0f6c54812c2430d6988c69d450a020140540200e8a88aa0d28114102b80000000000000000000000000000000000000000000000001ffe69d450a020140440a00e8a88aa0d08114102b901682245078ce0329cc095b103165092267412713d4d1a2b01a269d450a020140440200e8a88aa0d28114102b800000000000000000000000000000000000000000000000017fe695450a020140540a00e8a8ca80d28114102b800000000000000000000000000000000000000000000000017fe49d450a020140540a00e8a8ca80d28114102b800f07a96e22226624051844d4c1ec01dae32a2822c61115651af49d450a020140540a00e8a8ca80d08114102b80000000000000000000000000000000000000000000000001bfe49d450a020140440a00e8a8ca80d28114102b800000000000000000000000000000000000000000000000017fe29d450a020140540a00e8a8ca80d28114102b801907ad4320a2d71509384c04c1e7445cd2146132d8a10059db529d450a020140540a00e8a8ca80d08114102b80000000000000000000000000000000000000000000000001ffe29d450a020140540a00e8a8ca80928114102b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d450a020140540a00e8a8caa0570194100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d450a020140540a00e8a8caa0d2c114102a90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d450a020140540a00e8a8caa0d28114102b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C025
