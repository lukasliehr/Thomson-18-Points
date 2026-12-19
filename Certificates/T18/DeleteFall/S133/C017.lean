import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 272860 through 272861 of forest segment 133 (2 roots,
walk cost 456). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S133.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "18d28911740cb0a80921c6f6280b845062344978c2e3975c4e84954312022150140a00ca289a08b6000f800c1818d28911740cb0a80921c6f6280b845062344978c2e3978c43b4954312022150140a00c2a8da08b6000f800c1817030d316bd8a394440a00e641405a628688ef311c51867e58c4954312022150140a00c2a8d808ae000f800c181023ade3028293399069624091a6195ca445e7101904ac12d0e4954302022150140a00c2a8da08ae000f800c180000000000000000000000000000000000000000000000023fe4954302022150140a00c2a8da083e000f800c18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74954312022150540a00caa8da08be000b900518"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64954312022150540a00caa8da08be000f800c18"⟩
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
end Thomson18.Deletion.Images.Fall.S133.C017
