import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 230283 through 230298 of forest segment 112 (7 roots,
walk cost 517). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C213
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4302120140500a00eaa9c8a0af0054200790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "869d4302120140500a00eaa9ca20a5c015205510869d4302120140500a00eaa9c820afc015005128869d4302120140500a00ea09ca20afc01520aa40869d4302100140500a00ea89caa0ad012a401790869d4302100140500a00ea89caa0a5c12a405510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302120140500a00eaa9ca20a50015205790"⟩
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
end Thomson18.Deletion.Images.Fall.S112.C213
