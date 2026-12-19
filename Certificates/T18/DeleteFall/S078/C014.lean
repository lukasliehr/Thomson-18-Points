import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 161190 through 161193 of forest segment 78 (3 roots,
walk cost 370). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S078.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "17fe415411a022150540a00d700dd00da002c100f880000000000000000000000000000000000000000000000017fe415411a022150540a00d700dd00da002c1007880000000000000000000000000000000000000000000000017fe415411a022150540a00d700dd00d2002c100f8800353221288885a5ed71e06684a3238ef320405a60a644c18e4415411a022150540a00d700dd00d2002c1007880000000000000000000000000000000000000000000000017fe415411a022150540a00d700dd00ca002c100f881a919c317414c220a202ccf6280b8a049819c129de468cc3c66415411a022150540a00d700d900da002c100f881a919c317414c220a202ccf6280b8a049819c129de468e08d45415411a022150540a00d700d900da002c10078820b310516bd8a414613a40e645405a60811c6f338ad205210e4415411a022150540a00d700d900d2002c100f880647060b609a0895067a4ea3b46f4ad80114243422a721c683d415411a022050540a00d700dd00da002c100f880675a620110c8531ed815c168ca1219e77220912a2b031674e6415411a022050540a00d700dd00da002c1007880000000000000000000000000000000000000000000000023fe415411a022050540a00d700dd00ca002c100f881f0404716396651c824940d6422a02d271bcc8115a4704e8594415411a022050540a00d700d900da002c100f88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6415c11a022150540a00d700dd40da002c100f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7415c11a022150540a00d700dd40d8003d100b888415c11a022150540a00d700dd40da002e100788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S078.C014
