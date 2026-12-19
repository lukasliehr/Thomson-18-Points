import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 244769 through 244839 of forest segment 119 (18 roots,
walk cost 2128). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C079
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "c71448c695c1782034292b714e95b00208e115348f4182211469d410a023140500a00e2a8ca80540109100b880000000000000000000000000000000000000000000000023fe69d410a023140500a00e2a8ca805401091003880000000000000000000000000000000000000000000000023fe69d410a023140100a00e2a8ca80540109100b880000000000000000000000000000000000000000000000013fe699410a022140540a00e2a8ca805501940003980000000000000000000000000000000000000000000000023fe695410a120140540a00eaa0ca80d4001a0017880000000000000000000000000000000000000000000000023fe695410a120140140a00eaa8ca80d4001a0017881cd1997053125389002062f0b011829ab494ee40de61130fa7968d410a023140500a00e2a8ca80540109100b88000000000000000000000000000000000000000000000001bfe68d410a022140540a00e2a8ca805501941007980c1691eb530b10386712510401a67a98b104914b8a381e57d0668d410a022140540a00e2a8ca805501940003981650bc6c699c2502244a207285c95b2271880a811a87983162368d410a022140540a00e2a8ca805501101007880000000000000000000000000000000000000000000000023fe61d410a023140500a00e2a8ca80540109100b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d410a022140540a00eaa8ca8054019c100f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "569d410a022140540a00eaa8ca8054019a101788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "869d410a023140540a00eaa8ca80d4010c100f88769d410a023140540a00eaa8ca80d4010e100788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669d410a023140540a00eaa8ca80d4010d100b88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "869d410a122140540a00eaa8ca80d4000f811c08769d410a122140540a00eaa8ca80d4000b811d08"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "669d410a122140540a00eaa8ca80d4011a001788"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d410a122140540a00eaa8ca80d4011e000788"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨6,hex% "869d410a023140540a00ea88ca80550187902a40869d410a023140560a00ea88ca80550183902a40869d410a022140540a00eaa8ca80550083919508869d410a022140540a00eaa8ca80550082919588569d410a023140540a00eaa8ca80550082918588869d4102122148540a00eaa8ca80d40117815008"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "769d410a022140540a00eaa8ca80550194100798"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "569d410a022140540a00eaa8ca80550190101798"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "869d410a022140540a00eaa8ca80550192101788"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 18 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C079
