import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 203909 through 203909 of forest segment 99 (1 roots,
walk cost 230). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S099.C075
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe4914112120148520a40e8a942a37004a800550002e4914c334b10404f38d0b418905300d7846b4b84589ca95574914112020148520a40e8a942a37005a800550002f4914c334ae0445038d0b312085300d7846b4b84589db24be4114112120148520a40e8a942a37005a80055002043384978e206858551d684c56e394236004f2414d3239221b4114112020148520a40e8a942a37005a8005500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74914512120148520a40e8a942a37805a8015500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S099.C075
