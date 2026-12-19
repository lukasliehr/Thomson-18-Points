import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 226203 through 226203 of forest segment 110 (1 roots,
walk cost 329). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S110.C048
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe69dc10a021140500a00eaa94820568054200b90000000000000000000000000000000000000000000000001bfe69dc10a021140500a00eaa94800568055200b9006e49ca2401e48a9ab8198138d30284867adc26a22c028b308669dc10a021140500a00caa94800568055200b90161519cc2c49003c4919d0d520cd0322f2044e5a46581f8047c29dc10a021140500a00eaa94800568055200b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769dc10a021140500a00eaa94820d68055200b90"⟩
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
end Thomson18.Deletion.Images.Fall.S110.C048
