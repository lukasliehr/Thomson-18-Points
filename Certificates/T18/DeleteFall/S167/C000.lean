import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 342023 through 342025 of forest segment 167 (3 roots,
walk cost 759). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S167.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1101b221511e0709a7499656c1272b82b1c482029e662185468718050a021148560a8a9004980895005560d0300000000000000000000000000000000000000000000000023fe618050a021148560a8a9004980895005560d0300c26006f4c5103ac256a88e521801bcc25a4f1205b02b8cac77318050a021148560a8a9804980895005560d0301eb445812094749a0e195a0716240b6093bd0612c6a60381868318050a021148560a8a980498081d005560d03012d13d84300e3429d00ae25091c58344689d2b0310f1ab7399b318050a021148560a8a980498081d005560c0300000000000000000000000000000000000000000000000023fe318050a021148560a8a9800980895005560d0300000000000000000000000000000000000000000000000023fe318050a021148560a8a980098081d005560d0300b10aa03709a061169321e78342b49cae208038998a7a301110318050a021148560a8a9004980895005560d030061508f1340af238095b50c629061006f205ab49e2e8148011f318010a021148560a8a980498081d005560d030"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7718050a021148560a8a99549808ac010a10e830"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6718050a021148560a8a980498089d005560f030"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6718050a021148560a8a98049808bd005560e030"⟩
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
end Thomson18.Deletion.Images.Fall.S167.C000
