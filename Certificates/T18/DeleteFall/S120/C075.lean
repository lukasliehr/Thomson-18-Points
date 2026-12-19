import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 246549 through 246554 of forest segment 120 (4 roots,
walk cost 272). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S120.C075
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "ac59d2402831341c8689e3418251c1ea691c78b0024ac00c5849d430a022140540a00e8a89a801d0130100790000000000000000000000000000000000000000000000001bfe49d430a022040540a00eaa89a801f0130100780167605d0544ad320441a40f5300d43e2b11a0749065706e918549d430a022040540a00e8a89a801f013010078004e3a5610186c4360a7922509470321a471dea0093162f2c45449d420a022140540a00eaa89a801d013010079004f41943024313c1ab7158441a032848d53cee101914ac5087849d420a022140540a00e2a8da801d01301007900000000000000000000000000000000000000000000000023fe49d420a022140540a00e2a8da801d013010059008e4ace008ca85360c79a2209470311c77a1a24c5405b159d8e49d420a022140540a00e2a8da001d013010079004e3a5610186c4360a7922509470321a471dea0093162d0fd2349d420a022140540a00e2a89a801d0130100790000000000000000000000000000000000000000000000001ffe49d420a022140540a00e2a0da801d01301007900000000000000000000000000000000000000000000000023fe49d420a022040540a00e2a8da801d0130101780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d430a022140540a00eaa8da801f0130100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d430a022140540a00eaa8da801d0130101790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "849d4302022140540a00ea08da801fc17010aa40849d4302022140540a00eaa8da801fc070116008"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S120.C075
