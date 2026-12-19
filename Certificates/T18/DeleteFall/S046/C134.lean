import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 95436 through 95499 of forest segment 46 (6 roots,
walk cost 362). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S046.C134
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "cf4b561039881c0a71122a09a0a725a07a091288e362ed6888711c11a021100520a40a85455526040aa0082981c76044a0106879a095962d094f103c6c222061292d72e799a8711c11a021100520a40a85455526040aa00821800908dd1829ab43cc261ca462ccd48d0a81c45081c47c7fe1b8711c11a021100520a00a8559542a0408290aa080000000000000000000000000000000000000000000000023fe711811a021100520a00a8559542a0408290aa080c189005725a76214f12e037848b49c455191163803837dc19f511c11a021100520a40a854d51220448290aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7711c11a021100520a40a855d552a0448290aa088711c11a021100520a40a855d552a1448210aa08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "8791c11a021100520a40a855d012d540aa0082a88711c11a021100520a40a855d552e040aa008298"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8791c11a021100520a40a855d012c140aaa0aa10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8791c11a021100520a40a855d012d540a0a02a88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S046.C134
