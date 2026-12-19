import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 313642 through 313654 of forest segment 153 (3 roots,
walk cost 508). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S153.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "17fe4954702120100540a82a00e4aa270105a401548046510ef1b80d0c0b1625682198a40c2f101b02b9713a6f75694954702120100540a82a00e42a270115a4015400ed0962f53968610c01a4506818a81d2b12225718617928112a4954702120100540a82a00e42a270101f4158000000000000000000000000000000000000000000000000023fe4954702120100540a82a00e02a370105a4015480000000000000000000000000000000000000000000000023fe4954702100100540a8aa00e42a270101f4158001c85a84119d267960c69220094f1191ee4c1483096d6024758c4954702020100540a8aa00e42a270101f4158000000000000000000000000000000000000000000000000023fe4954702020100540a82a00e42a270101f0158081e931e0b6a9c34104503031036295898a81dcf2190508f040694954302120100540a8aa00e4aa370005a4015480000000000000000000000000000000000000000000000023fe4954302120100540a8aa00e4aa370005a40154022e09a095bd88690e01944a8b5503a560620ae11861792274684954302120100540a8aa00e42a370105a4015480000000000000000000000000000000000000000000000023fe4954302120100540a8aa00e42a370105a4015401e80a5cc53627818821940b49e2d5300b74106114647868692a4954300120100540a8aa00e4aa370005a401548"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74954702120100540a8aa00e4aa370101f415808"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954702120100540a8aa00e4aa370114a405548"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64954702120100540a8aa00e4aa370115a401548"⟩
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
end Thomson18.Deletion.Images.Fall.S153.C012
