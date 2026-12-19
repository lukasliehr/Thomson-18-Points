import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 403083 through 403204 of forest segment 196 (14 roots,
walk cost 1146). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S196.C041
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "23fe4954702108100500e8528889e1085802a405510000000000000000000000000000000000000000000000001bfe411450a029100520e8528a89a0295010312b0a00000000000000000000000000000000000000000000000023fe0954702128148500e8528a89a002382108290280000000000000000000000000000000000000000000000023fe0954700128148500e8528a89a002b8210829028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7491450a029140520e8528a89a02d5010312b0a0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491450a029148520e8528a89a02d50230a0a028"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8495450a028140500e8528a89c00dd0270a01710"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "84954702028140500e8528a8de10bc0017100a1884954702028140500e8528a8de10b5005510031884954702028140500e8528a8de00b50210a057108495450a028140500e8528a8de10dc0017100a188495450a028140500e8528a8de10da002b100518"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "74954702108140500e852888de10a5812a405510"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "74954702128140500e8528a8de10a58055004118"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "74954702128148500e8528a89a00ab821082b028"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "74910512028148520e8528a8da015015aa05550084954702128148500e8528a89a00ab82b080902884954702128148500e8528a8de00a18210a05510"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S196.C041
