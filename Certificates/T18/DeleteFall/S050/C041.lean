import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103340 through 103343 of forest segment 50 (3 roots,
walk cost 493). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C041
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "23fe7118312120108500ac0a85495442a85a01402a00000000000000000000000000000000000000000000000013fe6118312120108500ac0a8549544aa85e00402a016341627719e1801241314d69d2b00a212bd8a7120341b18d566118312120108500ac0a8549544aa81e00402a02050c46f1380d2312b321477458a418812880381dab7a62a0a66118312120108500ac0a85495448a84e01402a0050200c538d0d72df160549240a740cc10256d63d51139f45c06118312120108500ac0a05495448a84e01602a018f3340712c312c12e5110341a04745432858f3880b4b50259a6110312120108500ac0a8549544aa85e00402a01ed0c0690284b3b0d12a1c423a218190a608e5181a97aebdd5b6108312120108500ac0a8549544aa85e00402a00000000000000000000000000000000000000000000000023fe6108312120108500ac0a0549544aa85e00602a01a24b8e541223831eb0194149cae898817ada26291000f418225118112120108500ac0a854d0542a85a810aa201e62b868540910302d588e942a2e2186b030307a5a229dbacc32118312120108500ac0a8549544aa85e00402a0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118112120108500ac0a8549544aa85e81602a0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77118112120108500ac0a854d054aa85e810aa20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "57118312120108500ac0a8549544aa85e01602a0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S050.C041
