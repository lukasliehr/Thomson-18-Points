import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 322987 through 323087 of forest segment 157 (5 roots,
walk cost 181). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S157.C047
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1c92ace8819e11a80d1119102d31205c6831aa788e3414f8089495471a022000540a82a00e9e009e000f400c181c92ace8819e11a9a01119102d31285c6831aa788e34139d1ab495471a022000540a82a00e9e008e000f400c18000000000000000000000000000000000000000100e82031fff495471a022000540a82a00e9e001e000f400c18000000000000000000000000000000000000000100e82031fff495471a002000540a8aa00e9e001e000f400c18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8495471a023100540a8aa00ede0096000e10074874954712022100540a8aa00ede00948155100b507495451a022100540a8aa00ede00dd0007401618"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "6495471a022100540a8aa00ede009c000f401c185495471a022100540a8aa00ede009e000f400c18"⟩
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
end Thomson18.Deletion.Images.Fall.S157.C047
