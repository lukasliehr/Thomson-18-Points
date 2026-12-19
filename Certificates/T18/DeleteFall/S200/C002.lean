import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 411233 through 411583 of forest segment 200 (8 roots,
walk cost 592). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S200.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "149190af6356080506138f101d8252d31814246b9e33235b445695c302128150100e941aa801e006115010141816c20c514a140805a62b8ef61c022c2295a8241bdcd321840fd695c302128150100e9412a801e0061150101418128190b15b140785c6134f0600e5129698c0246b9e3321840fd6958302128150100e941aa801e0061150101418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "8691c10a029150520e9512a0b5600502021608588691c108128150500e911aa8b5008e0154800f108691c102028158520e951aa0b500aa810a220a4086918102128158520e951aa0b502aa0105120a40"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695c302128150500e951aa801e0061158101418"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "86198502229150520e95120caa8280310150aa407699c50a229150500e95020cb0088290aa4001708611c108328150500e911aa0b502a0111f015480"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S200.C002
