import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 343963 through 344060 of forest segment 167 (7 roots,
walk cost 356). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S167.C053
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "1702a627731e6504820206d6c12b02a27709887942430edc81069d4302120100540aaaa00c8aa0ad0017401218"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "749d4302120100540aaaa00edaa00d0158101750849d430a020100540aa0200edaa017a13410aac0669d4302120100540aaaa00ecaa0ad0017401218"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "749d4302120100540aa0200edaa0ad00aac01750749d4302120100540aaaa00eda80ad0205201750"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "74990102022100560aaaa40eda825505550502507489410a022108540aaaa00e5a82d504c0311740"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S167.C053
