import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 161195 through 161210 of forest segment 78 (5 roots,
walk cost 262). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S078.C016
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1ffe415c31a022150540a00d7009d4003c134102818000000000000000000000000000000000000000000000001ffe415411a022150540a00d700dd00dc000b801d180030a5eb628822a1c733611005a512d8a718833a6087c62b973415411a022150540a00d700dd00d40007801c180000000000000000000000000000000000000000000000023fe415411a022150540a00d700dd00940007801c1802a31da2016295c18e411e349824694f040dcf5080c8afa79ad415411a022050540a00d700dd00dc0007801c1814859a23209272c1af605c06988128df14c10e3ad8a102e48cc415411a020150540a00d700dd00dc0007801c1814881a23209272bd8e585a06bcc4094714c10e3ad8a102ea4cc415411a020150540a00d700dd00d4000f801c1814881a23209272bd8e585a06bcc4094714c10e3ad8a103a1de8415411a020150540a00d700dd00d40007801c180030a5eb628822a1c733611005a512d8a718833a6087c7594ec4154112022150540a00d700dd00dc0007801c18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "5415c11a022150540a00d700dd40dc000f801c188415c11a022150540a00d700dd40dc000b801d188415c11a022150540a00d700dd40d80038101f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8415c31a022150540a00d700dd4007c1341028188415c21a022150540a00d700d94017c13411a820"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S078.C016
