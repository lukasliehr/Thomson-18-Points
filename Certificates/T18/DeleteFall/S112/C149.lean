import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229998 through 230002 of forest segment 112 (2 roots,
walk cost 197). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C149
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "18e59c707a62a690c0288284b1703c5e8501c5199a2091a303469d0302020140500a00eaa8c820b500552057800000000000000000000000000000000000000000000000023fe69d0302020140500a00caa9c800b500552057800000000000000000000000000000000000000000000000023fe69c4302020140500a00caa9c800b50055205780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d4302020140500a00eaa9c020be8455200b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d4302020140500a00eaa9c820b50055205790"⟩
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
end Thomson18.Deletion.Images.Fall.S112.C149
