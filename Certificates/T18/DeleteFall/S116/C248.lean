import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239516 through 239516 of forest segment 116 (1 roots,
walk cost 300). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C248
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1bfe69d430a021140540a00eaa88a8017060120039012d54408389c37920559981714e98046f8b1622190a037c005b69d430a021140540a00e2a88a801706052003900000000000000000000000000000000000000000000000023fe69d430a021140540a00e2a88a801706042003900000000000000000000000000000000000000000000000023fe69d430a021140540a00e2a88a801706012003900cc3c061289a88a5ea711603b8a34c024321f1589aa603c087869d430a021140500a00eaa88a801706052003900000000000000000000000000000000000000000000000023fe699430a021140500a00eaa88a8095060120079010a3c0a2185267b62c711602b8e3310304c5e86896c50319cd9699430a021140500a00eaa88a801706052003901896c40b511c579a0138903714e97c58b8046642802237c085b49d430a021140540a00eaa88a801706052003901896c40b511c579a0138903714e97c58b80466428022343f58849d430a021140540a00eaa88a8017060420039020850d8f4c48b014460b4ee545801350f5c024325c519c7f12949d430a021140540a00eaa88a80170601200390000000000000000000000000000000000000000000000001bfe49d410a021140540a00eaa88a809506052007900464354008ce97422b79584298677048d43d30101515b0754fb499430a021140540a00eaa88a80170605200390"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d430a021140540a00eaa88a80970605200790"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C248
