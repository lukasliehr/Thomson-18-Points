import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 212580 through 212584 of forest segment 103 (2 roots,
walk cost 70). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S103.C060
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "417b8a3481063adb062a24091ee28cc25a4e86819182ab3805495470a120140540a00e8a88aa350101a00178816c1a5d183547308a00a08f62c0d5422970907285e6190d182d495470a120140540a00e8288aa350101a001788005425a11186c23d505ba27090c26a06573c0a81d2b6440904f495470a120140500a00e8a88aa350801a0017881ee1a83049e2668184289684b2303942e58148191e269bd3862495470a120140140a00e8a88aa350101a00178820f119116396950ca021c2d6460a02d274344e28ccf0918b01f495470a100140540a00e8a88aa350101a00178818b189ed444f0328242a40e521a06460612d27191ee28730410495470a020140540a00e8a88aa350111a0017880cc4a081114eb6a9d088de0190253c1067b9315344b600ad05a495470a020140540a00e8a88aa35011180017880e653c08489c16962b61203285c938c8f5b2303080a437e3886495470a020140500a00e8a88aa350811a0017881496b0f08a161118650388f5b0027b931829a6204a740f0e477495430a120140540a00e8a88aa350101a001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84954702120140540a00e8a880a350915f8454206495470a120140540a00e8a88aa350911a001788"⟩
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
end Thomson18.Deletion.Images.Fall.S103.C060
