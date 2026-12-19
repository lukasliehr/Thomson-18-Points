import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 93961 through 93963 of forest segment 45 (2 roots,
walk cost 293). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S045.C023
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "1bfe7118312120108500a40a85594122a85a1002aa001070cc20b50c3adf152485240af520c3124ed005cc5c6791a07118312120108500a40885594122a85a1002aa006d621443016289e0e0a5e53942483d2d138cb032281aa9a0487118312120108420a40a85594122a84a1102aa00000000000000000000000000000000000000000000000023fe7118112120108420a40a85540522a84a904aa201642890a6c1d13b0c3784094286959a2c034e57c08e104574216118312120108520a40a85594122a84a1102aa00000000000000000000000000000000000000000000000023fe6118312120108520a40a85594122a80a1102aa0000000000000000000000000000000000000000000000001bfe6118312120108520a40a85594022a84a1102aa006d708e0311ec82e2a2a12129d2f820c4089ab1aa2e0326e8d36118312120108520a40a85194122a84a1102aa00000000000000000000000000000000000000000000000023fe3118112120108500a40a85540522a85a904aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118312120108520a40a855d4122a85a1102aa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "17118112120108520a40a855c0522a85a914aa20"⟩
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
end Thomson18.Deletion.Images.Fall.S045.C023
