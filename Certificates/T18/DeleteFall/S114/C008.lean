import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 233855 through 234734 of forest segment 114 (34 roots,
walk cost 948). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S114.C008
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "2a73467308a0612295be082844f71c702018b499aa8a14c86869dc10a021140540200e2a80aa12091a4002f80000000000000000000000000000000000000000000000001ffe299c10a021140540a00aaa80aa120958580aa800000000000000000000000000000000000000000000000023fe2908112120148540a00eaa842a2d40542805580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "86998112120148540a40eaa842a2d40541805508749d4312120148540a00eaa842a3680142805588849d4312120140540a00eaa842a368015a001788749d4312120140540a00eaa842a368014a005788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76998112120148540a00eaa842a2d40542805588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7699c112120148540a00eaa842a2d40055814288"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨11,hex% "8699c10a120140540a00eaa80aa12095a8011f808699c10a120148540a00eaa80aa12095a8011780769dc312120140540a00ea0842a0a540aa405590869dc312020140540a00eaa842a0bc001c100f88769dc312020140540a00eaa842a0b4005c100f88869dc312020140540a00eaa842a0b4005a101788869dc312020140540a00ea0842a0bc00aa401f90869dc312020140540a00ea0842a0b540aa405590869dc212020140540a00ea2842a0be01a8400f90869dc312020140540a00eaa842a01e0170100f90869dc312020140540a00eaa842a0168174100b90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "8699c10a021140540a00eaa80aa12095a4002f888699c10a021140540a00eaa80aa12095ac000f8886998102021148560a40eaa80aa12095aa0554008699c10a021140540a00eaa80aa12095a8010f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨5,hex% "869dc10a020140540a00eaa80aa12091b4002f88769dc10a021140540a00eaa80aa12091ac000f88769dc10a021140540a00eaa80aa12091a4002f88869dc10a021140540a00eaa80aa12090aa8185884699c10a021140540a00eaa80aa120958580aa88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨8,hex% "861c4302120148540a00eaa80aa32095c0115780861c430a120140540a00eaa80aa32095c0111f80861c430a121140540a00eaa80aa32095c0110f80861c430a021140540a00eaa80aa32095c0112f80769dc30a020140540a00eaa80aa120913c000f88869dc30a021140540a00eaa80aa120912c000f88869dc10a020140540a00eaa80aa12091b8001f88769dc10a020140540a00eaa80aa12091bc000f88"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 34 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S114.C008
