import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 98701 through 98703 of forest segment 48 (3 roots,
walk cost 556). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S048.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "17fe5118112021108520a40a855d8027800aaa13e000000000000000000000000000000000000000000000000017fe5118112021108520a40a85598127800aaa13e001881114f8b96d31c238140958d8a4452d040c71388f286d9c835118112021108520a40a85598027800aaa13e00144894e040d2b831ed119c179ca1219114ada2741430300d8315118110021108520a40a855d8027800aaa13e00144894e040d2b831ed119c179ca1219114ada2741430302946b5118102021108520a40a855d8027800aaa13e000000000000000000000000000000000000000000000000023fe5118102021108520a40a855c8027800aaa13e00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "85118112021108520a40a855d8126800aaa1be10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "65118112021108520a40a855d8127800aaa13e10"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "85118112021108520a40a855d8127000aaa17e10"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S048.C018
