import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 97934 through 97952 of forest segment 47 (11 roots,
walk cost 977). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S047.C058
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "13fe5118112120108520a40a855c8127404aa2115100000000000000000000000000000000000000000000000023fe5118112120108520a40a85598022a00aaa5ac000000000000000000000000000000000000000000000000023fe4118112120108520a40a855c8127400aaa115100000000000000000000000000000000000000000000000023fe4118112120108520a40a85588127400aaa11510"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "75118112120108520a40a855c8127e04aaa10d1085118112120108520a40a855c8127004aaa17d10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "75118112120108520a40a855c8127c04aaa11d10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "75118112120108520a40a855c8127404aaa15d10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "75118112120108520a40a855d8527a00aa212d1085118112120108520a40a855d8526a00aa21ad1085118112120108520a40a855d8522a00aa25ad10"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "85118112120108520a40a855d8527400aa215d1085118112120108520a40a855d8527c00aa211d1085118112120108520a40a855d8527800aa213d10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "65118112120108520a40a855d8122a00aaa5ad10"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S047.C058
