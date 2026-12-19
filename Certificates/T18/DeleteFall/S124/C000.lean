import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 254056 through 255290 of forest segment 124 (59 roots,
walk cost 2611). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S124.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "816a14302cac344f0725e2310237a14d138a74c58082e244ea695410a021140500a00faa1c800560055200b901c8130908bda938cc00acaa5b1514b840440e50b4cf192db46d695410a020140500a00faa1ca80d8002c100f88000000000000000000000000000000000000000000000001ffe695410a020140500a00faa1ca80d8002c100b880600a5ab53044415e63c1d1008a16a98b71c64322297c1d845f695410a020140500a00fa89ca80d8002c100f8820a19cb1731eb491001182d6452b02910395c2699e3092f440a695410a020140500a00fa89ca20d8003c100f881ac30d4f740f112c050a4884298b8c0cd1012f205c7195f101d695410a020140500a00f8a9ca80d8002c100f880000000000000000000000000000000000000000000000023fe695410a020140500a00f889ca80d8002c100f880e10258e7b506115441c5701016c53425726283106783c5986b695410a020140500a00f889ca20d8003c100f880000000000000000000000000000000000000000000000023fe695410a020040500a00f8a9ca80d8003c100f80000000000000000000000000000000000000000000000001bfe691430a021140500a00fa09ca809680aa400b90223818083a5ea72da4604a28bd2728cc85316e0920013799c85691430a021140500a00fa01ca809680aa400b901a832d3163cae21c6102850601488adc26c0cf49ca120d1fc21685410a021140500a00fa09ca805680aa400b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨12,hex% "8695410a020140500a00faa9c820d501179055208695410a021140500a00faa9c820d501079055208695410a021140500a00faa9c82055018790552086954102120148500a00faa9c820d4015780552086954102120140500a00faa9caa0d4015e00078876954102120140500a00faa9caa0d4015a0017888695410a120140500a00faa9caa0d4011e0007888695410a021140500a00faa9caa0d4010e1007888691410a120148500a00faa9c822d4011780552086914102120148500a00faa9c822d401578055208695c31a022140440800faa940709c000f801c188695c11a022140440800faa94070d8003c100f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨8,hex% "8695410a020140500a00faa9caa0d28114102b907695410a020140500a00faa9caa0560194100f907695410a020140500a00faa9caa0568194100b907695410a021140500a00faa9caa0528184102b908695410a021140520a00fa09c820d5c0aa4055207695410a021140520a00fa09c0a0d5c0aa4454208695410a020140500a00faa9c82055c1951055208695410a021140500a00f829caa055c18514a840"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "6695410a021140500a00fa09caa0d680aa400b908695410a021140500a00f809caa0d284aa402b908695410a021140500a00f829caa0d284a8402b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8695410a021140500a00faa9c820d68055200b907695410a021140500a00fa09caa0d600aa400f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695410a021140500a00faa9c820d60055200f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨5,hex% "8695410a020140500a00f829caa0de04a8400f907695410a020140500a00f829caa0da04a8402f908695410a021140500a00faa9caa0d6000e1007887695410a021140500a00faa9caa0d6000b800d188695410a021140500a00faa9c820d70055200790"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "7695410a020140500a00fa09caa0de00aa400f907695410a020140500a00fa09caa0da00aa402f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "7695410a020140500a00faa9c820da0055202f908695410a020140500a00faa9c820da8055202b907695410a020140500a00fa09caa0dc00aa401f90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7695410a020140500a00faa9c820de0055200f90"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "8695410a020140500a00faa9c820dd00552017907695410a020140500a00faa9c820dc0055201f90"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "7695410a020140500a00faa9caa0da002c100f88"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "7695410a020140500a00faa9caa0da002e100788"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "6695410a020140500a00faa9caa0d8003c100f88"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨3,hex% "8695410a020140500a00faa9caa0de000e1007887695410a020140500a00faa9caa0dc000f801c188695410a020140500a00faa9caa0de000b800d18"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "6695410a020140500a00faa9caa0dc001e100788"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨5,hex% "7695430a020140500a00faa9caa0160134100f907695430a020140500a00faa9c82017c1341055207695430a020140500a00fa09caa017c13410aa408695430a021140520a00fa09c82095c0aa4055207695430a020140500a00faa9c82015c135105520"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "7695430a021140500a00fa09c82097c0aa405520"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨4,hex% "8695430a021140500a00faa9c820968055200b908695430a021140500a00fa09caa09700aa4007907695430a021140500a00fa09caa09600aa400f907695430a021140500a00fa09caa09680aa400b90"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨3,hex% "7695430a020140500a00f809caa09e04aa400f908695430a020140500a00f829caa09e04a8400f907695430a021140500a00faa9c820960055200f90"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append (single data18 hit18)))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 59 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S124.C000
