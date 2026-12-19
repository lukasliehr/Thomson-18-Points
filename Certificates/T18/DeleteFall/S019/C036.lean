import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 39346 through 39383 of forest segment 19 (7 roots,
walk cost 188). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S019.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "c10350b3a9c278d302922c090e97018a2b571188c883d44c89694c302120118500a80a0074aa2550042c055480c10350b3a9c278d302922c090e97018a2b571188c883d45089694c302120118500a80a0070aa3550042c0554818b43c60691d089ca64a8223a1c95c6021bcc42a9a00b0929af694c302120118500a80a0070aa2550042c055481854b961111a88a86f39a003848e4c5a67a062828ab6016f5bf694c302120108500a80a0070aa3550042c05548"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "7695c302120118500a80a0074aa2540157c60a108695c30a120118500a80a0074aa35501168005c87695c302120118500a80a0074aa3550007c156088695c302120118500a80a0074aa3550103c155088695c302120118500a80a0074aa3550003c15708"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7695c302120118500a80a0074aa3550142c055488695c302120118500a80a0074aa3550143c05508"⟩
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
end Thomson18.Deletion.Images.Fall.S019.C036
