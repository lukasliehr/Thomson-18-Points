import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 361408 through 361429 of forest segment 176 (7 roots,
walk cost 300). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S176.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1c43c0ca4bcb10b4480306b439513080c591ed4c02538dc2c75491450a028140400e01e851454378059100ab00130380cb51183689c8885e51c0253a58b891ed029061385001f491450a028140400e01e851454278259100ab001813c10a2ad31234660384f438023454c4b5e459ca180f4ad00491450a028140400e01e8514542782591008b00124138f15416f320232b40c6290e1012b899a71c08f28427d98491450a028140400e01e811454278259100ab0004881186080e36aa2972de52bc233b4462412c039115abe0187491440a028140400e01e851454278259100ab00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8491450a028140400e01e851454378259400af087491450a029140420e01e85145427005ab0270507491450a029140420e01e85145427805ab023050"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8495450a029140400e01e85145437820aa0187088495450a029140420e01e85145437820aa0183087491450a028140400e01e851454378259500ab08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495450a028140400e01e85145437820aa019708"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S176.C008
