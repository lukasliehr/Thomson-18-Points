import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 259309 through 259415 of forest segment 126 (19 roots,
walk cost 1236). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S126.C029
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "10558dd18354c218070a44f62c0d521e91448681dc119787c83695430a020140540a00e808ca8017c13404aa401a530a0e3c42c02c6a2212f5340c8a0c40896f80cae49cf407e695430a020140540200f2a8caa0168134000b900000000000000000000000000000000000000000000000017fe695430a020140500a00fa88caa0168134100b900000000000000000000000000000000000000000000000013fe695410a020140540a00f2a8caa0d8003a1007881a501d51730cb0910313d306004b8a90d095c9818833bcaf879695410a020140540a00f2a8caa0d8003a00078812f4018a240711382d394cb42a062340c8bc6112d272bbb0c11695410a020140540a00f2a8caa0d8002a1017881600a5cc88d44115063c1ed5882d0322971464321477c1d9c6c695410a020140540a00f2a8caa0d0003a101780085624e0185465b60e8a1e21942433ce9709a88456053283483695410a020140540a00f2a8caa0d0003a10078820a19cb1731eb491001182d6452b02910395c2699e3090af879695410a020140540a00f0a8caa0d8003a10078820a19cb1731eb491001182d6452b02910395c2699e3090afc79695410a020140540a00f0a8caa0d8002a101788047724a0185067b60c8a964194ef31022726086817153283483685410a020140540a00f2a8caa0d8003a1007880477a8a01852643a2d82d8428de62044e49e086817153283083685410a020140540a00f2a8caa0d8002a101788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7695410a020140540a00faa8caa0d8002b8035186695410a020140540a00f808caa0da04aa402f907695410a020140540a00f828caa0d804a8403f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6695410a020140540a00faa8caa0d8003e100788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨7,hex% "86954302020140540a00faa8c8a095c15510542086954302020140540a00faa8c8a015c17510542086954202020140540a00fa28caa015c17511a8408695430a020140540a00faa88a8015c1351605207695430a020140540a00faa8ca8015c13512052086954302020140540a00faa8caa015c0351170086695410a020140540a00faa8caa0d8003a101788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76954302020140540a00faa8caa017c034117008"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7695420a020140540a00fa28caa017c13411a840"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "6695430a020140540a00f808caa017c13414aa407695430a020140540a00faa8ca8017c134120520"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "6695430a020140540a00faa8caa0168134100b90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "76954302020140540a00faa8ca8017c17412052076954302020140540a00faa8c8a017c174105420"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "86954302020140540a00faa88a8017c174160520"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 19 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S126.C029
