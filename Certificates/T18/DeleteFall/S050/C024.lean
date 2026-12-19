import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 103245 through 103274 of forest segment 50 (8 roots,
walk cost 268). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S050.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "13fe795c312020100500a80a85495442a812a8402a00000000000000000000000000000000000000000000000023fe795c312020100500a80885495442a882a8402a0000000000000000000000000000000000000000000000001ffe795c312020100500a00885495442a882a8602a020d11d7163c0e1a0a60912a6454882da0099c4288ef1a7951b4795c312020100500880a85495442a882a8402a004d580ec40ccf4b8318154420d06831e13ada9101512b84c1a2795c312020100500880a05495442a882a8602a020d11d7163c0e1a0a60912a6454882da0099c4288ef1a794db4795c302020100500880a85495442a882a8602a01c862401599a71be30208aa290d14bd607410a08ce2635291a57954312020100500a80a85495442a812a8402a01c549d6f6341051a2808c822a19152da7791c6804401a6e1dbf7954312020100500880a85495442a882a8602a012d59c41618081ba11215ea2142682de08a1ca10ced627101a0794c312020100500a80a85495442a812a8402a00000000000000000000000000000000000000000000000023fe794c312020100500a80a05495442a812a8602a004f329ab414f048e20638812a20268d8e3ad2f504d10100c88d791c11a020108500ac0a85490540a84aa00aa201ed5984919c1053a28205852a226805e76114e00d6d1251fc8f711c11a020100500ac0a054d0548a85aa00aa20023615ea81a22681c43a50b4ada53bc0c1046a7120889b4e44d511c11a020100500ac0a854d0548a85aa00aa20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "8695c312120100500a80a854d5542a8800914a9887158312120108500ac0a854d0548a85d010aa2077118312120108500ac0a854d0548a85f010aa2087118312120108500ac0a85495448a85f01602a087118112120108500ac0a854d0548a85f810aa207711c11a020108500ac0a854d0548a85ea00aa208791c11a020108500ac0a854d0548a85aa00aa20"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5795c312020100500a80a8549544aa892a8602a0"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S050.C024
