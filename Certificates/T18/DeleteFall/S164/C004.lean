import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 335983 through 336038 of forest segment 164 (8 roots,
walk cost 564). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "e51c08a6090032d2f0ba2d0b88202ccc2a627835ea1a18b1c1718450a021108520a8ab90490085510423055000000000000000000000000000000000000000000000000023fe718450a021108520a8ab90090085510423055400000000000000000000000000000000000000000000000023fe318450a021148520a8ab90490085510423055000000000000000000000000000000000000000000000000023fe318450a021148520a8ab9009008551042305540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "871c0502020148520a8ab954b808d50141205508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "571c4502020148520a8ab804b808d50155005560"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "771c4502020148520a8ab904b808d50155005540"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "5718450a021148520a8ab9049808551142305540"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "8718450a021148520a8aa1549808b50e0060e0308718050a021148520a8aa15498087511521e00608718450a021148520a8ab904b80885105540a8308718050a021148520a8aa15498085511523e0060"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S164.C004
