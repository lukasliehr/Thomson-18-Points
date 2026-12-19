import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 207159 through 207161 of forest segment 101 (2 roots,
walk cost 176). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C053
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "12a785ab2b090044481b8e6321e26a990890205a46571c9dcd069d440a021140400a00e8a98aa05540858184081ac1a82758a20811e87152649ca38c16e09180119ea6a216438695450a021140500a00e8a98aa055408581840810e7856d330f1140091a885419f0629a22452b0046771782d28695450a021140500800e8a98aa05540858184080000000000000000000000000000000000000000000000023fe695450a021140500200e8a98aa055408581840822a21845581836a1c981de188c253a5702184e63d0d02afd10d695450a021140400a00e8a98aa05540858184081c530d0101c916416f6a5424189119ca11354f825c062c7a02868d450a021140500a00e8a98aa05540858184080000000000000000000000000000000000000000000000023fe68d450a021140500a00c8a98aa05540858184080000000000000000000000000000000000000000000000023fe68d450a021140500800e8a98aa05540858184081ac1a82758a20811e87152649ca38c16e09180119ea6a20f0f068d440a021140500a00e8a98aa05540858184080000000000000000000000000000000000000000000000017fe49d440a021140500a00e8a8caa0554085818408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d450a021140520a40e8a9c0a0554180945420"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d450a021140500a00e8a9caa0554085918408"⟩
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
end Thomson18.Deletion.Images.Fall.S101.C053
