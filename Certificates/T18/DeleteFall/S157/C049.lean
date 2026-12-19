import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 323091 through 323113 of forest segment 157 (7 roots,
walk cost 172). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S157.C049
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "17fe495471a022100540a82a00e9e0094001e1007481213380358a2561e0d411ea4942e21d6088ccf4098a83595492495471a022000540a82a00e9e009c001e10074806c821c203565206264a8ef2bc0d541221b82441e2c32e315b2495471a022000540a82a00e9e009c001e0007480022a1eb74143092274b0cd2a9ab009891b881799103c7f6dab495471a022000540a82a00e9e009c001c1007480032a14e68971206064b0ef4140c5892d1b82479e0a347d05c0495471a022000540a82a00e9e009c00161007480658340a60a214a1e7311cb4bca172c0c3988380a2a4344edc1495471a022000540a82a00e9e008c001e100748000000000000000000000000000000000000000000000001bfe4954712022100540a82a00e9e00bc0017400a180000000000000000000000000000000000000000000000017fe4954710022100540a82a00e9e00bc0017401a18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "84954712022100540a8a2006de00bd0017500ac884954712022100540a8aa00ede00bd00154012588495471a022100540a8aa00ede009d00074016188495471a022100540a8aa00ede009f00074006188495471a022100540a8aa00ede009c001e100748"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "84954712022100540a8aa00ede00bd001610074884954712022100540a8aa00ede00bc0017401a18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S157.C049
