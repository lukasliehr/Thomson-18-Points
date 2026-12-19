import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 213183 through 213194 of forest segment 104 (7 roots,
walk cost 635). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C038
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1260adaf8394811c650309102d8a689c98a0d0204a778dea43c69d450a020140540a00e8a88aa09401a01017900000000000000000000000000000000000000000000000023fe69d450a020140540a00e0a88aa09401a010179010638e2f5392d130050ac906818a4184b4c5f0205c71942c82a69d410a020140540a00e8a88aa09501a01017901260adaf8394811c650309102d8a689c98a0d0204a778c194ea69d410a020140540a00e8a88aa09401a010179004d3a8a018526431f172e04204a38184e49de8681715302c82a69d410a020140500a00e8a8caa09d01a01017800000000000000000000000000000000000000000000000023fe69d410a020140440a00e8a88aa09401a01017900000000000000000000000000000000000000000000000017fe695450a020140540a00e8a8ca809c01a0101f800000000000000000000000000000000000000000000000023fe695450a020140540a00e8a88aa09401a01017900000000000000000000000000000000000000000000000023fe695450a020140540a00e0a8ca809c01a0101f800000000000000000000000000000000000000000000000023fe61d410a020140540a00e8a88aa09401a01017900000000000000000000000000000000000000000000000017fe49d450a020140540a00e8a8ca809c01a0101f800000000000000000000000000000000000000000000000023fe49d410a020140540a00e8a8ca805c0190100f900000000000000000000000000000000000000000000000023fe29d450a020140540a00e8a88aa09401a01017900000000000000000000000000000000000000000000000023fe29d410a020140540a00e8a8ca805c0190100f90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "769d450a020140540a00e8a8caa05a8190102b90869d450a020140540a00e8a8caa05ac190102a90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "569d450a020140540a00e8a8caa05e0190100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "669d450a020140540a00e8a8caa09d01a0101790869d450a020140540a00e8a8caa05f0190100790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d450a020140540a00e8a8caa09c01a0101f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d450a020140540a00e8a8caa09f01a0100790"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C038
