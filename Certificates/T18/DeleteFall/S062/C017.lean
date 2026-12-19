import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 127939 through 127941 of forest segment 62 (3 roots,
walk cost 499). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S062.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "13fe69d430a020140540800e00f55032a0138001f800af5a00408cc953a2d81d8228e06205e7438498b1405b6dbc68695430a022140540800e00f55432a0138001b800000000000000000000000000000000000000000000000017fe695430a022140540800e00f55032a0138001f8012a680ef321c280e245958129d89784708a9ab110c803b4c8eb695430a022140540800e00f55032a0138001b800000000000000000000000000000000000000000000000023fe695430a022140540000e00f55032a0138001f801a80aa1163cce3a4441940b635488ac0e340e911065786ffd24695430a022040540800e00f55032a0138001f8002e5a060208a733d906aa29090d0195e2039074adaa8b072881695430a020140540800e00f55432a0138001f8008e5304008ca84b61179967214703382f3a0024c54d5b32cce3695430a020140540800e00f55032a0138001f800000000000000000000000000000000000000000000000023fe49d430a020140540800e00f55032a0138001f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d430a022140540800e00f55432a0138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "869d430a022140540800e00f55432a013a001788869d430a022140540800e00f55432a013e000788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S062.C017
