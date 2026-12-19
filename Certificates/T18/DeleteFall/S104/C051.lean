import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 213224 through 213322 of forest segment 104 (19 roots,
walk cost 1657). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C051
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1ae4116f4c46c01c26128b0501908a1a25bcc40b92329d7fc2c69d470a021140540a00e8a88aa0160003900a180000000000000000000000000000000000000000000000023fe69d470a021140540a00e8288aa0160003900a180000000000000000000000000000000000000000000000023fe69d470a021140540a00e0a8ca80160003900a180000000000000000000000000000000000000000000000023fe69d470a021140540a00e0a88aa0160003900a180000000000000000000000000000000000000000000000023fe69d470a020140540a00e0a8ca80160114100b900000000000000000000000000000000000000000000000023fe49d470a020140540a00e0a8ca80160114100b900000000000000000000000000000000000000000000000023fe29d470a021140540a00e8a8ca80160003900a180000000000000000000000000000000000000000000000013fe29d470a020140540a00e8a8ca80160114100b900000000000000000000000000000000000000000000000023fe29d470a000140540a00e8a8ca80160114100b901b04b8231110579a2b51d802c0ee884837a4464298b6831655a29d4702020140540a00e8a88a8015c154160420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "869d470a020140540a00e8a8caa007c134102818869d4702020140540a00e8a8caa017c134115008869d4702020140540a00e8a8caa017c034117008769d470a020140540a00e8a88a8015c135160520869d4702020140540a00e8a8caa015c135115008869d470a021140540a00e8a88a80154125960520869d450a020140540a00e8a8caa0dc001f801818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "569d470a020140540a00e8a8caa0160134100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d470a020140540a00e8a8caa0170134100790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4702020140540a00e8a88a8017c174160520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "569d4702020140540a00e8a8caa0160174100f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d4702020140540a00e8a8caa0170174100790"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "869d470a021140540a00e8a88a80960605200f90869d470a021140540a00e8a88a80968605200b90869d470a020140540a00e8a8caa0960114100f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨4,hex% "669d470a020140540a00e8a8caa01e0130100f90869d470a021140540a00e8a8caa096000e100788869d470a021140540a00e8a8caa096000f800c18769d470a021140540a00e8a8caa0960007900a18"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 19 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C051
