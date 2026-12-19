import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 257478 through 257481 of forest segment 125 (2 roots,
walk cost 121). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C044
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "694402b511e0889a7730c53b9232898b83c8102a266a1e1482691c10a021140500a00f2a84aa2d20024102b88149781ab2b0911c04e404e6419e46a99180c205a4e513ae0822691c10a021140500a00f2a84aa2d00025102b8820f410d15312d1b8071142b646064280b4bc8d138e3095764a1691c10a021140500a00f2a84aa0d00025102b8820b199116388f2a82901c4d6450a02e062344e3a5e128e9ed14691c10a021140500200f2a84aa2d00025102b88149405ab2c49003c4e198ec520c46819183c225a46571ff54b7611c10a021140500a00f2a84aa2d00025102b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "6691c10a021140540a00faa84aa2d20025102b888691c10a021140540a00faa84aa2d6000d100b88"⟩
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
end Thomson18.Deletion.Images.Fall.S125.C044
