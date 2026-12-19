import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 284250 through 284262 of forest segment 138 (6 roots,
walk cost 543). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S138.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "17fe6954302022150540a00d2a8ca809e0150100f800000000000000000000000000000000000000000000000017fe6954302022150540a00d2a8ca809a0150100b900000000000000000000000000000000000000000000000017fe6954302022150540a00d2a8ca009e0150100f80131530e3208a85c1af704c0818832b8ef8a1a14ad8a1013686a6954302022150540a00d2a88a809e0150100f800000000000000000000000000000000000000000000000023fe6954302022150540a00d2a88a809a0150100b901a53291183987584820246f62c0a8a4ee1350f8142430c0ac326954302022150140a00d2a8ca809e0150100f8007162900110c75b60e795218146433cee0b50912a2b030cad8d6954302022150140a00d2a8ca009e0150100f800d1638a2184eb6a9e98110080cae3bd06205316896c502decc56954302022150140a00d2a88a809e0150100f8007162900110c75b60e795218146433cee0b50912a2b030cb58d6954302022150140a00d2a84a809e0150100f8008e6a8a7425915bc1018446410d07a4ee52d806c461114eb5a56954302022150140200d2a8ca809e0150100f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "86954302022150540a00daa8ca801d017010179086954302022150540a00daa8ca801f0170100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "66954302022150540a00daa8ca809e0150100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "7695430a022150540a00daa8ca809e000b9005188695420a022150540a00da28ca809c01a8401f907695420a022150540a00da28ca809e01a8400f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S138.C042
