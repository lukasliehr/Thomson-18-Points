import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 315381 through 315391 of forest segment 153 (7 roots,
walk cost 490). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S153.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "18d21e0a445eb70cc028829535278450c02dc51bcc20918083f6994502120100540a8aa00e8aa2d40055010a480cd0218a82de5710e30a45102d278354c138b1418811bd628526984502120100540a8aa00e8aa2d40055414a4016f21a093c5ca68d802882853609396286016e1bcc20918043f6984502120100540a8aa00e8aa2d40055014a4816f21a093c5ca68d802882853609396286016e1bcc2093748f06984502120100540a8aa00e8aa2d40055010a480000000000000000000000000000000000000000000000023fe6984502100100540a8aa00e8aa2d40055414a40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "66994502120100540a8aa00ecaa2d40055414a48"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨4,hex% "76994502120108540a8aa00ecaa2d4005741420886994502120108540a8aa40ecaa2d4015040154886994502120108540a88240ecaa2d40155402ac076994502020108540a8aa40ecaa2d40155410a10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "76994502120100540a8aa00ecaa2d40057414a08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76994502020108540a8aa00ecaa2d40157410a10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S153.C028
