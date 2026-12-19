import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 310479 through 310486 of forest segment 151 (5 roots,
walk cost 615). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S151.C136
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1a959c60411c579a0c50622094e9891e382dc6429a0133af4054914502120108500a8aa40f5422d4005544d500000000000000000000000000000000000000000000000001bfe4914502120108500a8aa40f5422d4005540d50018e219026a623801e55056749cb05c4235340e23d0c11a6b43e4914502120108500a8aa40f5402d400554455200235a50e23411128e5640cf4080c50de6734a122e078a60bc1d4914502120108400a8aa40f5422d4005544d500000000000000000000000000000000000000000000000001bfe4114502120108500a8aa40f5422d4015544d50016e31122521e7806256818329d301862b6a90f2380c308b60684114502120108500a8aa40f5422d4005544d500082724cb0b0111c0ef6a9054188f1a982704ad044f05a6ae8cf4114502120108500a8aa40f5402d400554455201606a82811c6e23cb134189208c87862e0314329d2b6c3609174114502120108400a8aa40f5422d4005544d500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74914502120108500a8aa40f5422d4015544d520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "84914502120108500a8aa00f46a2d4015744f02074914502120108500a8aa40fd422d4015544552084914502120108500a8aa40fd4a2d40155445420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "84914502120108500a8aa00f44a2d4015744f420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S151.C136
