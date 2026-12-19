import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 217677 through 217678 of forest segment 106 (2 roots,
walk cost 169). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S106.C059
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "151219c04ac2f40ce5809ac80d0d0815159cae23cc24b0acc92499450a022140540a00e8a89a829a0005102b881b150de83b8905840562446821aa88cef13160225c13173908c499450a022140540a00e8289a82da0025002b880410312881951595a3791c742c612b8e96b00a3089183dee88e499450a022140540200e8a89a82ca002f80a410003205d0134ac4acd13a90f2300d520c2384654be0b746dac8a499440a022140540a00e8a89a82da0025002b8822958910798a7691c0628618b16538de28350a4982e0131b9a1499440a022140540a00e0a8da02ca002f80a4100c1281a859d4e12471811ec20c286816933151788a78392d1a1499440a022140540200e8a89a82da0025002b880a112d28899506bd83710075a0c3395c96b00a8888f805a31a0499440a022140540200e8a89a82ca002f80a4100000000000000000000000000000000000000000000000023fe499440a022140500a00e8a8da02ca002f80a4101650a41180d82328ee411af62c040a62670ca7809487b6575ae499440a022040540a00e8a89a82ca002f80a4100000000000000000000000000000000000000000000000023fe499440a022040540a00e8a89a82ca002e80a418003205d0134ac4acd13a90f2300d520c2384654be0b746db08a499440a020140540a00e8a8da82da0025002b881e45892871d51040656858641a2b185e96b140240ae11f8c9a2499410a022140540200e8a89a82ca002f80a4100000000000000000000000000000000000000000000000023fe499410a022040540a00e8a89a82ca002f80a4102271a9e8698905a5850044e8a1a0594ee3320a225e110e305ad099440a022140540a00e8a8da02ca002f80a410"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6499450a022140540a00e8a8da82ca002f80a418"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6499450a022140540a00e8a8da82da0025102b88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S106.C059
