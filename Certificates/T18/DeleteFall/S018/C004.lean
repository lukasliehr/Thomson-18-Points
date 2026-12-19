import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 37087 through 37088 of forest segment 18 (2 roots,
walk cost 272). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S018.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "497102601c685bd9053625090cf114e38214c039316ad62811695c10a021100500a80a0074aa25541ac000fc0000000000000000000000000000000000000000000000001bfe695c10a021100500a80a0074aa25541ac000ec81288814b1c04f0b8cd395847a9062058d8c065101693b98441f695c10a021100500a80a0074aa25541ac000ec0000000000000000000000000000000000000000000000001bfe695c10a021100500a80a0074aa15541ac000fc012059df04282230da42c58e131a0285ea8adc7190c84c005034695c10a021100500a80a0070aa25541ac000fc00412414b48d00795c63b1b1038e50898d5a46433d518223b068695c10a021100500a00a0074aa15541ac000fc0000000000000000000000000000000000000000000000001bfe691c10a021100500a80a0074aa25541ac000fc0091324605156c8350e784e281c643212b7142f545a01300d865615c10a021100500a80a0074aa25541ac000fc0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695c10a021100500a80a0074aa35541ac000fc8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8695c10a021100500a80a0074aa35541af0003c8"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S018.C004
