import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 370963 through 371347 of forest segment 181 (31 roots,
walk cost 1018). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S181.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "6c514ef705028820b6a4863958b1c08f125a070628518bc59f691c10a029148020e01e950c1425500a800882806c514ef705028820b6a4863958b1c08f125a070628518bc19f690c10a029148020e01e950c1425500a804882806c514ef705028820b6a4863958b1c08f125a070628518bd59f681c10a029148020e01e950c1425500a8048828"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8691c10a021140420c01c951c1450365ab04a8208691c10a021140420c01c951d1450365ab00a8208691c10a021140420801c951d5450365a8010b88869dc302128140400e01e9515540a50055004318769dc302028140400a01e9515540b4000b805d18869dc202028140400e01e9515140b401a8205f10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨5,hex% "8691c10a021100420c01e951c1440375ab04a8207695c30a020140400c01c951c14503613f04a8208695c10a021140400801c951d5450361ad000b887695c10a021140420c01c951c1450361ab04a8207695c10a021140420801c951d5450361a9000b88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7695c10a021100420c01e951c0440371ab04aa207695c10a021100420c01e951c1440371ab04a820"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8695c30a021100420c01e951c14403712b04a820"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6695c30a020100400c01e951c14403713f04a820"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨9,hex% "8691c10a029148420e01e951d042d500a8008a286691c10a029148420e01e951c142d500a804882886954302128140400e01e151d04720215f00aa208695410a028140400e01e151d5472021b4002f088695410a028140400e01e151d5472021b5002b088695410a029140400e01e151d5472021a5002b088695410a029140420e01e151d5472021a1002b088695410a028140400e01e151d5472020ab0195087695c30a020100400c01e951c04403713f04aa20"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨5,hex% "86918102028140420e01e951d542c1855500aa1086918102028140420e01e951d142d5855500a8207691c10a029140420e01e951d540c0858010ab108691c10a029140400e01e951d5405585801105188691c10a029140420a01e951d542c0010b90a818"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "7691c10a029140420e01e951d042d580a8200a287691c10a029140420e01e951d142d180a8202a10"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 31 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S181.C012
