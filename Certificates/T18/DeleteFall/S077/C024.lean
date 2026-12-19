import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 158423 through 158423 of forest segment 77 (1 roots,
walk cost 239). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S077.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1a97284b3b0917c0612a006418ef8a98e809601a4ad207835ac41d430a022140540a00d70145426a012e0003882293ac106bdca414612184c8b149581c881de230ca12348dcd041d430a022040540a00d70145426a013e0007800000000000000000000000000000000000000000000000017fe41d430a020140540a00d70145436a012e000788000000000000000000000000000000000000000000000001ffe41d430a020140540a00d70145436a010e000788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "641d430a022140540a00d70155436a013e000788"⟩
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
end Thomson18.Deletion.Images.Fall.S077.C024
