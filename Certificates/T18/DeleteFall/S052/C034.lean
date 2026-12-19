import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 107439 through 107439 of forest segment 52 (1 roots,
walk cost 311). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S052.C034
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "ed1bc303444e020896154b531c880c0121a2b115e969c600837198102120108520a40895515527a01290025080ec1b82f3444d020898154b50d8e4400121a2b115e969efa18c7198102120108500a40895515527a01290025080000000000000000000000000000000000000000000000023fe7198102100108500a40895515527a01290025080000000000000000000000000000000000000000000000023fe7198002120108520a40895515527a0129002508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77198102120108520a40a95555527a0129002518"⟩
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
end Thomson18.Deletion.Images.Fall.S052.C034
