import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 308883 through 308890 of forest segment 150 (8 roots,
walk cost 404). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S150.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "13fe699c502020100500a0aa40f0aa2d501150150080000000000000000000000000000000000000000000000017fe6990502020108500a8aa00f4aa2d505520015480000000000000000000000000000000000000000000000023fe698c502020100500a0aa40f0aa2d501150150080000000000000000000000000000000000000000000000023fe619c502020108500a0aa40f0aa2d501150150080000000000000000000000000000000000000000000000023fe619c502020100500a0aa40f0aa2d50115015008047890ca0ac101bd0e625a57a0c408d4c1160d038f15a67e0662998502020108500a8aa00d4aa2d505124015480688852a23c1012cec719a57a143090cc6c0a202e277257b06b2990502020108500a8aa00f4aa2d50552001548"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "66998502020108500a8aa00f4aa2d5055240154866998502020108500a8aa00f4aa2d50552001748"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "8699c502020100500a8aa40f4aa2d501554102508699c502020108500a8aa00f4aa2d501554102488699c502020100520a8aa40f4aa2d501550102507699c502020108500a8aa40f4aa2d5015501014876998502020108500a8aa00f4aa2d50543405508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6699c502020108500a8aa40f4aa2d50115415008"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S150.C028
