import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 259720 through 259753 of forest segment 126 (9 roots,
walk cost 349). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S126.C053
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1a87402c59a27789201a8854b8ef8b1622c10a0046669367c486954302120140540a00f2a84aa02c01481017900000000000000000000000000000000000000000000000023fe6954302120140140a00f2a8c2a02d01481017801484c40b60a01799c53b483724e512d917c0662040a435194456954302120140140a00f2a84aa02d01481017901484c40b60a01799c53b483724e512d917c0662040a434d88fc6954302120140140a00f2a84aa02d014810178006f4058a22410144ed714cb322032340c53ca112e277263c8bf6954302120140140a00daa8c2a02d01481017800000000000000000000000000000000000000000000000023fe6954302120140140a00daa84aa02d0148101780000000000000000000000000000000000000000000000001ffe6944302120140540a00f2a8caa02c01481017901c87a82d61a27809201ac8549df162c4e2c10a0046669333c266944302120140140a00f2a8caa02d01481017900000000000000000000000000000000000000000000000023fe6944302120140140a00f2a8caa02d01481017800000000000000000000000000000000000000000000000023fe6944302120140140a00daa8caa02d0148101780"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "7695430a120140540a00faa8caa08d00079014187695430a120140540a00f828caa08f04a84007907695430a120140540a00faa8ca808f02052007907695430a120140540a00faa8ca808d0205201790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "76954302120140540a00faa8caa02f014810079066954302120140540a00faa8caa02d0148101790"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "76954302120140540a00faa8ca80a5020520579076954302120140540a00faa8c8a0af005420079086954302120140540a00f828c8a0afc05424a840"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S126.C053
