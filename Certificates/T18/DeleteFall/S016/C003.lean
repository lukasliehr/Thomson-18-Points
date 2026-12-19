import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 33784 through 33784 of forest segment 16 (1 roots,
walk cost 136). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S016.C003
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1ffe699c502020108500a40a0070aa51545aa0055c0000000000000000000000000000000000000000000000001ffe698c502020108500a40a0070aa51545aa0055c0000000000000000000000000000000000000000000000001ffe299c502020108500a40a0074aa51545aa0055c000d4ac411a08e2bcd13c18a208c8805c07a8653a56d644510212994502020108500a40a0074aa51545aa0055c000c728411a08d2c4d03bd693104f4402e028653a56d6452f0a82994502020108500a40a0074aa51505aa0055c000c7a4a622c701442d3b90a321e2241407046c6ad272c4081d22994502020108500a40a0074a851505aa0055c0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699c502020108500a40a0074aa51545aa0155c0"⟩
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
end Thomson18.Deletion.Images.Fall.S016.C003
