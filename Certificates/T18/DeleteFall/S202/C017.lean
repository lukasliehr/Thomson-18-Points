import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 415693 through 415740 of forest segment 202 (6 roots,
walk cost 172). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S202.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "23fe6914102029110520e9502a8d008c1815400aa100303206e595e4881a2624ea3c12c28d601382f521a489803d566114102029150520b9502a8d00a81815400aa101e4531a24b8710402b29cc841a2a6b88f580411c12c29c66c866114102029150520a950aa8d00ac1815400aa101e4531a24b8710402b29cc841a2a6b88f580411c12c29d7c5986114102029150520a950aa8d00a81815400aa101a03ade5438712402c128c9419aa891c202de161d232c1711146114102029110520e950aa8d00a81815400aa101a03ade5438712402c128c9419aa891c202de161d232c171d146114102029110520e9502a8d00ac1815400aa10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "8691010a029150520f950aa8d00ac1855000aa108691410a028150500f950a28d00ad5011710a84086954102128158500f950aa8900b0031a801570086140302128158520e910aa8d00be0415510548086140302128158500e950aa8d00be04117015018"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "66914102029150520f950aa8d00ac1815400aa10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S202.C017
