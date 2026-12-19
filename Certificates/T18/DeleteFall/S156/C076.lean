import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 320893 through 320897 of forest segment 156 (3 roots,
walk cost 299). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S156.C076
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "17fe49d4702122100540a8aa00e9a802e01481007500000000000000000000000000000000000000000000000013fe49d4702122100540a88a00e9a802f01481007401e0125cd818e14146b2315102e2d6088171d2a30caf4425bd8549d4702122100540a08a00e9a802f01481007401107b464124ea71626585802c1e77046854524331ab101394f849d4702122100540288a00e9a802f014810074000a11c8c28c2b4392f89a0d184860311029dc25b54f4c4bbc8649d4702102100540a8aa00e9a802e01481007500000000000000000000000000000000000000000000000023fe49d4502122100540a88a00e9a802f01481007401e00b20871cc22a48a1b5710362b1382433149394687c29c81949d4302122100540a8aa00e9a802f014810074010c6bc4119d267162a59200285c77c0644c5483096d6014d46849d4302122100540a8aa00e9a802e01481007501c00adf069cc22a0891b151031b1589c121949394687c3b709849d4302122100540a88a00e9a802f0148100740"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d4702122100540a8aa00eda802f0148100750"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d4702102100540a88a00eda80ad012a801750"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "849d4702102100540a88a00eda80af012a800750"⟩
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
end Thomson18.Deletion.Images.Fall.S156.C076
