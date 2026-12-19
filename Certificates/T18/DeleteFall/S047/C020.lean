import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 97455 through 97455 of forest segment 47 (1 roots,
walk cost 307). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S047.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "22a0b06d2380f140cb49ca88990a63890180450ada77a56b56e5918112020108520a40a855d4122a84aa002a800000000000000000000000000000000000000000000000023fe5918112020108520a40a855d4022a84aa002aa00615a62860a00791453b8cd6a4e202de57306121a2a8211d9105918112020108520a40a8559c022a84aa002aa00000000000000000000000000000000000000000000000023fe5918112020108420a40a855d4122a84aa002a800000000000000000000000000000000000000000000000023fe5918112020108420a40a855d4022a84aa002aa00000000000000000000000000000000000000000000000023fe5918112020108420a40a8559c122a84aa002a800000000000000000000000000000000000000000000000023fe5918112020108420a40a8559c022a84aa002aa00000000000000000000000000000000000000000000000023fe5908112020108520a40a8559c122a84aa002a80000000000000000000000000000000000000000000000001bfe5908112020108520a40a8559c022a85aa002aa00000000000000000000000000000000000000000000000023fe5908112020108520a40a8559c022a84aa002aa00000000000000000000000000000000000000000000000023fe1918112020108520a40a855d4122a84aa002a800000000000000000000000000000000000000000000000023fe1918112020108520a40a855d4022a84aa002aa0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "45918112020108520a40a855dc12aa85aa002aa0"⟩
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
end Thomson18.Deletion.Images.Fall.S047.C020
