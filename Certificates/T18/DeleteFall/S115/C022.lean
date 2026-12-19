import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 235876 through 235889 of forest segment 115 (5 roots,
walk cost 1064). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "23fe698c102020148540a40eaa00aa2d40055810a100000000000000000000000000000000000000000000000017fe499c10a021140540a00eaa04aa2d40107800a1816153da028ccc3c51013924311c26a22f094e95814383349c44499c102020148540a40eaa04aa2d40055810a100000000000000000000000000000000000000000000000023fe499c102020148540a40eaa00aa2d40055810a100000000000000000000000000000000000000000000000017fe499c102020148540a40aaa84aa2d40055810a1012f1b42b62a04881c2418e53a60572d8a88c22021e469900908499c102020148540a40aaa04aa2d40055810a10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7699c102120148540a00eaa84aa2d400550143888699c102021140560a00eaa84aa2d40154010b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699c102120148540a00eaa84aa2d40055814288"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6699c102020148540a40eaa84aa2d40155810a10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6699c10a021140540a00eaa84aa2d40107810a18"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S115.C022
