import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 176327 through 176327 of forest segment 86 (1 roots,
walk cost 162). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S086.C034
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe49d470a220140500a00e829502015403594d5001e70a482401c569a2b62a032862938c8272e064340c7a9f808149d430a220140500a00e829502015403594d500000000000000000000000000000000000000000000000001bfe495470a220140500a00e829502015413514d5000000000000000000000000000000000000000000000000013fe495470a220140500a00e829502015403594d5000000000000000000000000000000000000000000000000023fe495470a220140500a00e829502015403584d5000000000000000000000000000000000000000000000000023fe495470a220140500a00e829502015403514d5001aa29c09411c179a0c58a23094e98907062dc67a802435c88da495470a220140500a00e829502005403594d5001ab504653118982227789c029c618a60f4188b629a270367d31495470a200140500a00e829502015403594d500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d470a220140500a00e829502015413594d520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S086.C034
