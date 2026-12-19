import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229752 through 229766 of forest segment 112 (7 roots,
walk cost 752). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C067
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe69d410a020140500a00caa9ca80968114100b800000000000000000000000000000000000000000000000017fe699430a020140500a00caa9ca80928114100b900000000000000000000000000000000000000000000000023fe699430a020140500a00caa9ca80920114100b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d430a020140500a00eaa9c82097c114105520869d4302020140500a00eaa9caa017c160105418"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d430a020140500a00eaa9caa0968114100b90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669d430a020140500a00eaa9caa0960114100f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "569d4302020140500a00eaa9c82097c154105520769d4302020140500a00eaa9c02097c154145520869d4302020140500a00ea09caa097c15410aa40"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C067
