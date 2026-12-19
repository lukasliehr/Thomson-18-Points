import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 91080 through 91117 of forest segment 44 (10 roots,
walk cost 675). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C090
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1ffe71d8112021100520a40a85515526a0120802a880000000000000000000000000000000000000000000000023fe71d8112021100520a00a05544126a012a802aa006179da44814271a2b2b208285e768889581c61b22882acee0271d8112021100520a00a05454126a012a802aa00000000000000000000000000000000000000000000000023fe71d8012021100520a40a85514126a00aa802aa00e1111e9899c86346a2ac10581a931c446222a1b8af8079dda271d8012021100520840a8551412ea00aa802aa00e1111e9899c86346a2ac10581a931c446222a1b8af8060b66e71d8012021100520840a85514126a00aa802aa0000000000000000000000000000000000000000000000001bfe3198112021108520a40a855505278002e10aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "87198112021108520a40a8555412ea01aa102aa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "471d8112021100520a40a8555412ea01aa802aa0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "87198112121108520a40a855555270012c00741877198112121108520a40a855555268012c00b41887198112121108520a40a85554127a012c102aa087198112121108520a40a85550527a012c10aa20871d8312021100520a40a8555412ea012a802aa0871d8112021100520a40a8555552ea01a0802a88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77198112021108520a40a85550527a012e10aa20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "77198112021108520a40a85550127a012e10aaa0"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S044.C090
