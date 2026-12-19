import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 320251 through 320258 of forest segment 156 (4 roots,
walk cost 755). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S156.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "ad189902440f0a4c8728eb5310383402310258adee3a401c124954702120108540a8aa00e9a815210424055481c8640e168a207912b195464b8f15bc812c1a01186a62222c2b4954702120108540a8aa00e9a814210424055481496b10780626594440386f4ac027b8f1835883102550d078064954302122108540a8aa00e9a81521042405548000000000000000000000000000000000000000000000001ffe4954302122108540a8aa00e9a8150104240554814b1020d7c46c220a13a4ce53560622111186129d2f23a31c54495430212210054028aa00e9a81521143405508047291d133c3002c6a4312d6214d008c408e0b7b8b149d0742d4914702120108540a8aa00e9a81521142405508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495470a122108540a8aa00e9a81521112401548"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954702122108540a8aa00e9a01520157409430"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "64954702122108540a8aa00e9a81521143405508"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "64954702122108540a8aa00e9a81521142405548"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S156.C017
