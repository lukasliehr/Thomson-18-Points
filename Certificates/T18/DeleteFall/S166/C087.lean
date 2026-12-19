import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 340362 through 340372 of forest segment 166 (5 roots,
walk cost 355). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C087
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨17,hex% "16a110ed7c50c494618180e50d60622303a5a2338af204e7c015190502021148520a8aaa149d026a215c004828109685838a9e2700e5810cb58d277b40a844a1209887191c80c5190502021148520a8aaa149d026a015c0048280cd48544831e5700e288d0b1ad278280d784b14304471b350115190502021148520a8aaa149d026a005e0048280000000000000000000000000000000000000000000000023fe5190502021148520a8aaa1499026a015c00482816c08cf0744ca2a4826a00f5300b1c228309a9395c4785f200b5190502021148520a8aa8149d026a215c00482812a309a48adc378101814ec58ce9681508942f1310e21b6b4045190502021148520a8aa8149d026a205e0048281078a560605a270dea31205784a74ada474603008c8530b14795190502021148520a8aa81499026a215c004828000000000000000000000000000000000000000000000001ffe5190502021148520a8aa8049d026a215c0048281e83442a024503adcc195a472225090cc540ef100696af9c86a5190502021148520a8aa8049d026a205e004828000000000000000000000000000000000000000000000001ffe5190502021148120a8aaa149d026a005e0048281c72c4890202f341ab12983719112848262a077b4034ad3ec445190502021148120a8aa8149d026a205e0048280e60216f644ae0a4446a870501881ada233a30490253bc0542b5190502001148520a8aaa149d026a015c00482810233cb0228090c4ed1b1cb331c12080a444af6ac703a6214775190502001148520a8aa8149d026a215c00482816c08cf0744ca2a4826a00f5300b1c228309a9395c4784168835190402021148520a8aaa149d026a015c004828000000000000000000000000000000000000000000000001ffe5190402021148520a8aaa149d026a005e004828109685838a9e2700e5810cb58d277b40a844a12098871a3284d5110502021148520a8aaa149d026a015c0048280cd48544831e5700e288d0b1ad278280d784b14304471a5a06d5110502021148520a8aaa149d026a005e004828"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "65190502021148520a8aaa149d026a215e004828"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "85190502021148520a8aaa049d026a8081515e20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "75190502021148520a8aaa049a026aa13e00b028"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "85190502021148520a8aaa049e026aa13e00302885190502021148520a8aaa049e026aa11e202828"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S166.C087
