import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 71566 through 71575 of forest segment 34 (2 roots,
walk cost 165). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S034.C025
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "2b13cc941623501d069187491c51860762c0d5090f89ac448a495430a222100540a80a0069c009d02782017c014780dee44569218a00b04d53dac0093142e0629dc1191ccdb7495430a222100540a80a0069c008d027c0007d00000000000000000000000000000000000000000000000023fe495430a222100540a80a0069c008d023c2007d018a5a1ee80da029027488d102dac4c5f01b881399422a1675b5495430a222100540a80a0069c001d027c0007d0165525cd781822062640cf02816d6262f70c2481c4832b68db2495430a222100540a80a0069c001d023c2007d01814962e835061280b19c8f6ac0c544867a448704678177d193495430a220110540a80a0069d009a025c000bd01844162f6c12b19c061282e6a9805c5024bcc4740e3095c9cd2495430a220110540a80a0069d001e0254200bd00a8530811992772db078a20090672b8cf4c10a8b562600e28d4495430a220110540a80a0069c009a025c200bd0000000000000000000000000000000000000000703e820427ff495430a202110540a80a0069d009e005c200fc002a100c82bc6964570711a73114309cb04300d5892f8b906488495430a202110540a80a0069d009e005c200bd0027518402c528641af591c35188129c6f4a20e5880d8b377890495430a200110540a80a0069d009e025c200fc002b13cc941623501d069187491c51860762c0d5090f89ac3c8a495430a022110540a80a0069c009d02782017c00000000000000000000000000000000000000000000000023fe495430a022110540a80a0069c001d027c0007d00442ba0d00d510a50f32cec4348e60049314237c1513af4b1c0495430a022110540a80a0069c001d023c2007d0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6495430a222110540a80a0069c009d027c2017d0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495430a222110540a80a0069d009e025c200fd0"⟩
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
end Thomson18.Deletion.Images.Fall.S034.C025
