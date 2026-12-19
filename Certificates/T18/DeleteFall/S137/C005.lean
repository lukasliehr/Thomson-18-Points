import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 281566 through 281569 of forest segment 137 (3 roots,
walk cost 441). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S137.C005
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "1ae6094f3a4d02c40b20468321908bc8d5016938c2e115be879495c11a022150540a00d2a08848dc000b800d1816561dc4185464b511809e020c2d33e29395c883162502f2c84495c11a022150540a00d2a08848d4000b801d181ae6094f3a4d02c40b20468321908bc8d5016938c2e115be479495c11a022150540a00d2a088485e000b800d1810912c907a9c338181334b103169115ca844e30b50f21ac802d495411a022150540a00d2a0c848dc000b801518000000000000000000000000000000000000000000000001bfe495411a022150540a00d2a0c848dc000b800d18"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7495c11a022150540a00d2a8c848de000b800d18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495c11a022150540a00d2a8c848dc000b801d18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7495c11a022150540a00d2a8c848de000f800c18"⟩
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
end Thomson18.Deletion.Images.Fall.S137.C005
