import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 340388 through 340389 of forest segment 166 (2 roots,
walk cost 450). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C097
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe5190502021148520a8ab8149b022a211e0018281ee628a2321a988e0438161396304bc2e4286b690cc00af480a5190502021148520a8aaa149d022a215c004828003405cc7ad4449446834f100d6d131493bc24322057440440c5190502021148520a8aaa149d022a205e004828109685838a9e2700e5810cb58d277b40a844a12098871859c6b5190502021148520a8aa2149d022a215c004828"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "75190502021148520a8aba149f022a211e001828"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "65190502021148520a8aba149d022a215e004828"⟩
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
end Thomson18.Deletion.Images.Fall.S166.C097
