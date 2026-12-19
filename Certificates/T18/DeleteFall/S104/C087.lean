import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 213500 through 213510 of forest segment 104 (3 roots,
walk cost 402). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C087
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "1cb7b111541a7308a008c89629f14ba0b0350728446190e741469d470a120140540a00e0a88a800d060520179004e43d4008cc93ae0c895a4195d0090cd43ce9101515b178c5369d470a120140540a00e0a88a800d06042017900892c0e0185465b62e621e22b82430ce9809a87c5605310c86869d470a120140540200e0a88a800d06052017900444060a1a40f3c4cd730ab335032080c53ce50c1717261c42e69d470a120040540a00e0a88a800d0605201790000000000000000000000000000000000000000000000001ffe69d470a020140540a00e8a88aa08d0015800298000000000000000000000000000000000000000000000001ffe69d470a020140540a00e0a8caa08d0015800298000000000000000000000000000000000000000000000001bfe69d470a020140540a00e0a88a808d0605201790205411b15bd4e49c611180c64548681693bcc2838a32068807669d470a020140540a00e0a88a808d06052007901e5411b05c54e49c611180c53228681693bcc2838a320610ce769d470a020140540a00e0a88a808c060520079016428a0a4b06d0382f320f10348642a2c588237c12e29e59c2469d470a020140500a00e8a8caa08d0015800298000000000000000000000000000000000000000000000001ffe29d470a020140540a00e8a8caa08d0015800298000000000000000000000000000000000000000000000001bfe29d470a020140540a00e8a88a808d06052017901064b88208cea7ae2c815a028cee090c87c5301354c5834a41d29d470a020140540a00e8a88a808d060520079004d3b92008cc87aa2b8158428cee804866a1e9101515b13fd8e29d470a020140540a00e8a88a808d06042007901c54118f5c54d49c611181050191435693bcc2838a3206ec90129d470a020140540a00e8a88a808c06052007900cd2c461381845a60f521c271481824e3309717a1a062b294af29d470a020140540200e8a88a808d0605200790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d470a120140540a00e8a88a808d0605201790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d470a120140540a00e8a8caa08d0015801298"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4702120140540a00e8a8caa0254148105590"⟩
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
end Thomson18.Deletion.Images.Fall.S104.C087
