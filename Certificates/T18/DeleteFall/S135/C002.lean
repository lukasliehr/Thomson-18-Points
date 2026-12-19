import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 276551 through 276910 of forest segment 135 (27 roots,
walk cost 1628). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S135.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "23fe69d4302022150540200c2a88a80168174000b900000000000000000000000000000000000000000000000023fe69d4302002150540200c2a88a80168174000b900000000000000000000000000000000000000000000000023fe69d4102022150540200c2a88a80168174000b900000000000000000000000000000000000000000000000017fe6954302020150540a00caa8ca801a8170100b90000000000000000000000000000000000000000000000001bfe49d4302022150540a00c2a8ca801e8170100b80000000000000000000000000000000000000000000000001bfe49d4302022150540a00c2a8ca80168170100b901a2411717412c19c060a8af6280b8a1a24bcc40b8f0194e60fb49d4302022150540a00c2a8ca80148154100b900000000000000000000000000000000000000000000000023fe49d4302022150540a00c2a8ca80048174100b900000000000000000000000000000000000000000000000023fe49d4302022150540200c2a8ca80168174000b900000000000000000000000000000000000000000000000023fe49d4302002150540200c2a8ca80168174000b900000000000000000000000000000000000000000000000023fe49d4102022150540200c2a8ca80168174000b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "769d430a120150540a00caa88a8302900f811c08869d4302120150540a00caa88a8302900b815d08869d430a120150540a00caa88a8302900b811d08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨9,hex% "869d4102023150560a00caa8ca80d48154000b908699410a023150540a00caa8ca82c2802b80a1188699410a023150540a00caa8ca82c2800b80a9188699410a023150540a00caa8ca82d2002d100b8886994102023150560a00caa8ca82d08154002b9086994102023150560a00caa8ca82d48154000b90869d4302120150540a00caa8ca8102915a001788869d4302020150540a00caa8ca8102917c000f88769d430a020150540a00caa8ca8102913c000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "769d410a023150540a00caa8ca80d2002d100b88769d410a023150540a00caa8ca80d28029100b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d4302022150540a00caa8ca8015c035117008"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "869d430a022150540a00caa8ca8005c135102818769d4302022150540a00caa8ca8015c135115008"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "869d430a022150540a00caa8ca8007c134102818869d4302022150540a00caa8ca8017c134115008769d430a022150540a00caa8ca80148135100b90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d430a022150540a00caa8ca80160134100f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "569d4302022150540a00caa8ca80168174100b90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "869d4302023150540a00caa8ca80968154000b90869d4302022150540a00caa8ca80160174100f90"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "869d4202022150540a00ca28ca801fc17011a840769d430a022150540a00caa8ca801e0130100f90"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "769d4302022150540a00caa8ca801e8170100b90"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 27 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S135.C002
