import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 317494 through 317550 of forest segment 155 (10 roots,
walk cost 369). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S155.C014
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d4702120108540a8aa00e9a000ba152129520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "749d470a120108540a8aa00e80808ba685245420749d470a120108540a88200e8a808ba02ac68520849d4702120108540a8aa00e8a808ba150168520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "849d4702120108540a8aa00e9a00aba205029428849d4702120108540a8aa00e8a80aba205068428849d4702120108140a8a200e8a80aba10ac68520749d4702120108540a8aa00e8a802ba142168520849d470a120108540a8aa00e9a80892285201550749d470a120108540a8aa00e8a80892685201550"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S155.C014
