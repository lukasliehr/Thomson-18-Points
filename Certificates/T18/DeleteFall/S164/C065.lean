import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 337123 through 337181 of forest segment 164 (8 roots,
walk cost 323). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S164.C065
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1ffe7994502020140520a8ab15421402a814114a8200000000000000000000000000000000000000000000000017fe7994502020140420a8ab15521402a814114a820171040a76bc681194c2242e83940592251218668d270bfa15c27994502020140420a8ab15421402a814114a82000000000000000000000000000000000000000062a80a01b7ff7984502020140420a8ab155a1402a814114a82000000000000000000000000000000000000000062a80a01b7ff7984502020140420a8ab155a1402a814110a8200000000000000000000000000000000000000006aaa062007ff7984502020140420a8ab15581402a814114a82000000000000000000000000000000000000000062a80a01b7ff7984502020140420a8ab15521402a814114a82000000000000000000000000000000000000000062a80a01b7ff7984502020140420a8ab15421402a814114a8200000000000000000000000000000000000000000000000013fe7194502020140420a8ab155a1402a814114a8201f03088d4c4ee430202ad43542286184159d2f1b40e292b79ab7194502020140420a8ab155a1402a814110a82016e3b4304c4cf40c80609455311070e2159de9014c2691a988d6984502020140520a8ab155a1402a814114a820"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "87194502020140520a8ab955a042a0115504aa208699450a021140520a8ab905a04480905544aa2016994502020140520a8ab955a04480915504aa2087990502020140520a8ab9053542aa8580205540"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "87994502020140500a8ab955a144a084a820551087994502020140500a8ab905a144aa805544a8208719450a021140520a8ab905a042a0105544aa20"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "87994502020140520a8ab955a1402a814114a820"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S164.C065
