import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 305118 through 305131 of forest segment 148 (11 roots,
walk cost 238). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S148.C027
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "512406859c255340e625e68382430d671314043db1496eedaf495430a322150140a00d38003800fc0282060680000000000000000000000000000000000000000000000023fe4954302222150540a00d38003808ec02820706805023c113b9212a86b619a8641ca08c86481623bcb14353599f4954302222150540a00d38003808dc02820706802669c118398a414444ac6f62c0a7a44819dd0310258b435ccd4954302022150540a00d38043808dc028207068000000000000000000000000000000000000000000000001ffe495410a322150540a00d340438083c02820b0680000000000000000000000000000000000000000000000023fe495410a222150140a00d340038083c32a00b86020e0b620110c863d6929d436c4d071ca1220491a80b7b279916495410a122150540a00d340438083c02820b0680000000000000000000000000000000000000000000000023fe495410a023050140a00d340438003c32a10b860"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨8,hex% "8495430a322150540a00d38041808fc0142078688495430a323150540a00d380438087c0386050488495430a323150540a00d340438087c03860a0488495430a323150540a00d380438087c0282070688495430a323150540a00d3c0438087c0282030688495430a323150540a00d340438087c02820b0687495430a223150140a00d3c0438083c32a1038607495430a223150140a00d340438083c32a10b860"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8495430a322150540a00d34043808fc03860a0486495430a322150540a00d38043808fc0282070688495430a322150540a00d34043808fc02820b068"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S148.C027
