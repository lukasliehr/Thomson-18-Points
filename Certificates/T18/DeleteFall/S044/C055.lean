import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 90730 through 90740 of forest segment 44 (6 roots,
walk cost 388). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C055
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "13fe3198112020108520a40a85545522a012b04a510000000000000000000000000000000000000000000000001ffe3198112020108520a40a85545522a012b04a508000000000000000000000000000000000000000000000001ffe3198112020108520a40a85545522a012b04a118000000000000000000000000000000000000000000000001bfe3198112020108520a40a85545522a012b0485181238058551220689c859de64bc253b46b8904062a06720769033198112020108520a40a85145522a012b04a51000a2a18f1c089689c189ccb1a9853b410438417a566245ea8c13198112020108500a40a85545522a012b04a5100855c0470186f53a2d0a5882b906205e71018a8452d1ad6b13e3198112020108420a40a85545522a012b04a5100000000000000000000000000000000000000000000000017fe3198102020108520a40a85545522a012b04a510000000000000000000000000000000000000000000000001ffe3198102020108520a40a85545522a012b048518"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "87198112020108520a40a85554127a812b102aa087198112120108520a40a855555270012900751877198112120108520a40a855555278012900351887198112120108520a40a85555527a012900251877198112120108520a40a855555268012900b518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "87198112020108520a40a85555522a012b04a518"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S044.C055
