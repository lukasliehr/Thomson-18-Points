import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337345 through 337400 of forest segment 164 (9 roots,
walk cost 693). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C090
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "4019de589201419cc4adaa5a5a50904019dc6629f144270d65719050a02114052088ab1549c0089000a103838000000000000000000000000000000000000000000000001ffe719050a021108520a8ab0149c00890454407a102236a8072b88f64169320418990a79cae209835a601034e3886719050a021108520a8ab0149c00890454403a3004d09e2458183321d02a5ea6902582560119c71b1117ab06848719050a021108520a8aa8149c00890454403a300000000000000000000000000000000000000000000000023fe7190508021108520a8ab0149c00890454407a1006803dac310eb129300c5c5111c16b1062c12b02a271bd2b468319050a021148520a8aa8149c00890454407a101a53c4890202e33d9012963710c889422629e7834034ae9f85f319050a021148520a8aa8149c00890454403a30000000000000000000000000000000000000000000000001ffe319050a021108520a8aa8149c00890454403a30"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "8719050a021148520a8ab9549e0089000a1038388719050a021148520a8ab9549c0088010a10783887190502021148520a8ab9549c00090116107a307719450a021148520a8ab8049d022aa14a0048288719050a021148520a8ab9549d00280110114a38"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7719050a021148520a8ab9549c0089000a107838"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7719050a021148520a8ab8149e00890454403a30"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6719050a021148520a8ab8149c00890454407a30"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7719050a021148520a8ab8149f00890454401a30"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S164.C090
