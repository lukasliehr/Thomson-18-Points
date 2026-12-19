import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 205409 through 205426 of forest segment 100 (5 roots,
walk cost 401). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S100.C097
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "15a5e219c8e2c0d16a988219a8185e2701453a56c846cf42d495c702120108500a00e8a942a370005280158820b2390c899e750ca01242d5c52e032071350a2bcc309300d96495c702120108500a00e8a942a370005200158808580a2b5306d0382f320e96bc864298b008238452e29e90099495c702120108500a00e8a942a350005280158818d42c43541f1704862a4e042927845cb13c241958d30200daa495c702120108500a00e8a942a2700052801588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8495c702120148500a00e8a94a237001578015208495c70a120148500a00e8a94aa37001128015888495c702120148500a00e8a94aa37000078156087495c702120140500a00e8a94aa370015e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495c702120148500a00e8a94aa3700152801588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S100.C097
