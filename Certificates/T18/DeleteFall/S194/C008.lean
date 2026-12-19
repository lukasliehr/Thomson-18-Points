import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 399303 through 399307 of forest segment 194 (2 roots,
walk cost 93). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S194.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "e36a5617454c320442c00f5080b7a1a971a27192056043b059415410a229150500d7028a025000794d000b448000000000000000000000000000000000000000000000001ffe415410a229050500d7028b0350007945000b44802a644c3435678240523c4e71c4053d3032d0d20d8189567c89415410a229050500d7028b025000794d000b44802b744477b14381509200cd71d6f02a092158130d0d88895db6415410a229050500d7028b025000794d000b40808b4960d31c2e5440313d8833448606077814b744834961048a415400a229150500d7028a035000794d000b448000000000000000000000000000000000000000000000001bfe415400a229050500d7028b035000794d000b44808f1156673543845090b0e031e0b509a92142c7450f180ee9b3415400a229050500d7028b035000794d000b40808c0ade23212d8446a2b80731da2441c44a80b1c4ac785975a1415400a229050500d7028a035000794d000b448"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8415410a229150500d7028b035008794d000b4487415410a229150500d7028f035008794f0003048"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S194.C008
