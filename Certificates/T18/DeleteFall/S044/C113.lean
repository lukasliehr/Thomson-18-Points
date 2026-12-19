import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 91307 through 91310 of forest segment 44 (3 roots,
walk cost 505). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S044.C113
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "23fe7118112021100520a40a05455522904aa0114900000000000000000000000000000000000000000000000023fe7118112021100520a40285455522904aa1116800000000000000000000000000000000000000000000000023fe3198112021100520a40a85555422904aa1104900000000000000000000000000000000000000000000000023fe3198112021100520a40a85555422004aa1116900b03384a1ac0f0c4ed221893410e2054c008af88d6d3a7df23a3198112021100520a40a85545422904aa0114900000000000000000000000000000000000000000000000023fe3198112021100520a40a81555422904aa111490203485aa61624701e259d064c4a76ac6c784405220471afd8ce3118112021100520a40a85555422904aa111490"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "87198112021100520a40a85555522944aa111490"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "57198112021100520a40a85555522904aa111690"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "87198112021100520a40a85555526900aa111690"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S044.C113
