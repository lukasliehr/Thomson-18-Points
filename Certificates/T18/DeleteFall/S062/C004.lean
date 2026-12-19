import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 126998 through 127014 of forest segment 62 (7 roots,
walk cost 376). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S062.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "85b4c129c8e1bc504c54c110c8701e11c14d5a4e56464300b69d4302020140500800e00f55432a816a80558008b134c50b0111c14e7a1274186472a050880d644ef5a48502c69d0302020140500800e00f55432a816a805580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869d430a020140540800e00f55432a813a001788869d430a020140540800e00f55432a813e000788869d430a020140540800e00f55432a8138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302020140540800e00f55432a816a805588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "869d4302020140540800e00f55432a8178001f88869d4302020140540800e00f55432a817a001788869d4302020140540800e00f55432a816a005788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S062.C004
