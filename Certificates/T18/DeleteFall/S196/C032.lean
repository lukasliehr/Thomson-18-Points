import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 403062 through 403064 of forest segment 196 (3 roots,
walk cost 199). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S196.C032
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe4910502128148500e8528a89e12d40551010308000000000000000000000000000000000000000000000001bfe4910502128108500e8528a8de02d405510103080c78a5630940c1410f6a9c4798811a1a271611501875a76181d4910502128108500e8528a89e12d405510103080000000000000000000000000000000000000000000000023fe4110502128108500e8528a89e12d40551010308"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84910502128148520e8528a8de02d405550210a074910502128148500e8528a8de12d40555010308"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74810502128148500e8528a85e10d4055705c030"⟩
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
end Thomson18.Deletion.Images.Fall.S196.C032
