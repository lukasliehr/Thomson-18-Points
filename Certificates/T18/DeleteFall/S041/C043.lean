import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 85377 through 85390 of forest segment 41 (5 roots,
walk cost 899). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S041.C043
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1bfe5190502120108520a40a855455368255404a808000000000000000000000000000000000000000000000001bfe5190502120108520a40a855455368055404a8080000000000000000000000000000000000000000000000013fe5190502120108520a40a855455268255404a8080000000000000000000000000000000000000000000000017fe5190502120108520a40a855055368255404a8080000000000000000000000000000000000000000000000013fe5190502120108520a40a855055368055404a8080000000000000000000000000000000000000000000000013fe5190502120108520a40a055455368255404a8081e4129916c109394617180b62a235b40e424e2340af2075d4ea5190502021108520a40a85505536804dc010e000472a54f8b98858cc0690305818a1a4ed72205788d1091fc8341190502120108520a40a855455368255404a8080472a54f8b98858cc0690305818a1a4ed72205788d1093544d91190502120108520a40a855455368055404a8080000000000000000000000000000000000000000000000023fe1190502120108520a40a855415368055404a8080000000000000000000000000000000000000000000000023fe1190502021108520a40a85545536804dc010e00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "65190502021108520a40a85545536824fc010e0885190702021100520a40a85545536825f4012a80"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "75190502121108520a40a855455368255c04a808"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "75190502121108520a40a85545536824f0013c08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "75190502121108520a40a85545536824e0017c08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S041.C043
