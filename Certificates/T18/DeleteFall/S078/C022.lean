import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 161627 through 161627 of forest segment 78 (1 roots,
walk cost 319). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S078.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "75b603208a1719ec522290b4a7711e300a064ad8a44562c5c415411a023050540a00d7009e00d2003a202f801693104f8398a414613b41102d8a1262881c6f338ad2069e985415411a023050540a00d7009a00d2003a202f800000000000000000000000000000000000000000000000023fe4154112023150540a00d7009a00d2003a202f8010d889e63a88e2846c8240b78da88100a1456c3a4ae3070b59f4154112021150540a00d7009e00d2023a002f801c6404717b14d29c824ac1060171428491bcd0395a4704ecd474154112021150540a00d7009a00d2023a202f800500a4ef00d51215a642dcc441812804970da431d517ad821ba415401a022150540a00d7009e00d2003a202f80188088915b8cd49d402bc706004a445653c0c91b42e790f69284154012021150540a00d7009e00d2023a202f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6415411a023150540a00d7009e00d2023a202f90"⟩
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
end Thomson18.Deletion.Images.Fall.S078.C022
