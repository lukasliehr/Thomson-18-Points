import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 382823 through 382967 of forest segment 186 (12 roots,
walk cost 570). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S186.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "17fe4158312120108400d702851454403b6e0005780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74150712121108420d702851454403b6f0015480"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64158712120108400d702851454403b6e0015780"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨8,hex% "841d0702120108400d7020504547682a07615780841d450a021100420d7020504547682a0761ab00861d8712020100400d702851454403b168805f08761dc712020100400d702851454403b12b015508861dc51a020100400d702851454403b1b5002b08861d851a021100420d702851454403b1ab0150808615c712120100400d702851454403b6a0015f008615c71a120100400d702851454403b6a0011f00"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "841d0702128148500d7020514547682117015088741d0702120108420d7020504547682a07615580"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S186.C012
