import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 261109 through 261284 of forest segment 127 (18 roots,
walk cost 505). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S127.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "23fe295411a020140540a00f8a8ca00528194102b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨10,hex% "8695411a022140540a00faa8ca00508195102b908695411a023140540a00faa8ca00548185100b908695411a023140540a00faa8ca00508185102b908695411a023140540a00faa8ca0015c18510a0188695411a023140540a00faa8ca005500839185087691411a023140540a00faa8ca02c2808390aa088691411a023140540a00faa8ca02d2002d100b888691411a023140540a00faa8ca02d20025102b888691411a122140540a00faa8ca02d4011e00078886954302122148540a00faa8ca8003c152101418"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8695411a023140540a00faa8ca00568184100b907695411a023140540a00faa8ca00528184102b908695411a022140540a00faa8ca00548195100b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6695411a022140540a00faa8ca00528194102b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "8695411a023140540a00faa8ca00d6000b9005188695411a022140540a00faa8ca00d60114100f908695411a022140540a00faa8ca00d28114102b908695411a022140540a00faa8ca00568194100b90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 18 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S127.C036
