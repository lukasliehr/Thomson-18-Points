import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 393765 through 394208 of forest segment 192 (12 roots,
walk cost 840). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S192.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "23fe4158302128140500d602951c900a444a82017100000000000000000000000000000000000000000000000023fe4148302128140500d702951c900a444a8201710"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "84158302028140500d7029514940bc44e8201f107415c302028140500d702951c940bc04a8201f108415c302028140500d702951c940bd04a82017108415c30a028140500d702951c9401f813014a82074158102128148500d702951c840d4015784aa20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64158302128140500d702951c9400f815894a820"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8411c30a128140500d50295149408f85a084e820"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "64158302128140500d702951c940ad44a8201710"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "76158302128150500d702950054351115a8017088615c10a029150500d70295005434111af00a03086158102128158500d70295005435111a801578086158102129158520d30295005435111a801d480"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S192.C012
