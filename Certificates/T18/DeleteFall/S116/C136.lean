import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238853 through 238856 of forest segment 116 (2 roots,
walk cost 159). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C136
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "13fe699410a020140540a00eaa8ca829a0025002b880c74440c595a170a037a924714674b1620be11500864371f47c699410a020140540a00e2a8ca82da0025002b880475b4a34018181a2a7a5c429c61725e412e066819142916139699410a020140540a00e228ca82da0025002b881c920a0d4446f0282b29ccc535116008682c411bd2e29ca5994699410a020140440a00e2a8ca82da0025002b880015b543110e561a2f821c928c8171ded009264298b844e3058699400a020140540a00eaa8ca82da0025002b881ac024f15bcae219411a050601488c165709a649c6123de245c691410a020140540a00eaa8ca82da0025002b880d048dc72a04f005915116d2410d014237a991589c931c925a4689410a020140540a00e2a8ca82da0025002b881494340b61223809c1798e549c6572d9183c22029062356d85c499410a020140540a00eaa8ca82da0025002b880000000000000000000000000000000000000000000000017fe499410a020140540a00eaa0ca82da0025002b881c71160d3442f020891ad4c535116004121a0b7146f49f8f986499410a020140540a00e2a8ca82da0025002b8818b288f18392d518612200f62c0a44607489a678cae207b4985499410a020140540a00caa8ca82da0025002b881e92098e444700282b29ccd5222c0348682c411bd2e29ca5594499410a020140440a00eaa8ca82da0025002b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8699410a020140540a00eaa8caa2de000d100b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699410a020140540a00eaa8caa2da0025102b88"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C136
