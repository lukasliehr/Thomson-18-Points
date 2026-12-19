import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 232480 through 232625 of forest segment 113 (20 roots,
walk cost 1113). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S113.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "8f714f183569520611180c62e0f50127419a2744a3204c8c0e49d430a120140500a00eaa9d08005c01d1454201850350208cc45a62f53a0728482744e3334098214c5bf5847449d430a120140500a00eaa9508005c01d145420006611f15c0ad0b8483a46a629a643d60110704b8253c75847449d430a120140100a00eaa9d08005c01d1454200000000000000000000000000000000000000000000000023fe49d430a120140100a00eaa9508005c01d1454201ca220c0185257b20d59e22094f1218704b84d43d60530c881f49d4302120140500a00eaa950a005c154145420106289640302d3c5c9829e330c25429a2244f07b00e4ad8ac2b49d4302120140500a00eaa950a005c05c1454200cb51d31741a460ca20202f6280b49e0f689d12a0c408d8594e49d4302120140100a00eaa950a005c05c1454200013a56419446431d06c5ea11025199a071de8531698445002549d4302020140500a00eaa9d880b8001c100f881a77ac708a1c2300a40a9895b1e9885c202a07291a819be346441d430a120140500a00eaa9d02003c11c145500000000000000000000000000000000000000000000000001ffe41d430a120140500a00eaa9d00003c11c145520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨7,hex% "849d430a120140500a00eaa950a005c11d14d420649d4302020140500a00eaa9daa0bc001c100f88849d4302020140500a00eaa9daa0bc001e100788749d4302020140500a00eaa9d820be0055200f90749d4302020140500a00eaa9d820bc0055201f90649d4302020140500a00eaa9d820bd0055201790849d4302020140500a00eaa9d020be8455200b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "849d4302120140500a00eaa950a005c15d14d420749d430a120140500a00eaa9d02005c11d145520649d430a120140500a00eaa9d0a005c11d145420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "849d4302120140500a00eaa950a085c15514d420749d4302120140500a00eaa9d02005c15d145520749d4302120140500a00eaa9d0a005c15d145420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "749d430a120140500a00eaa9d0a007c11c145420749d4302120140500a00eaa9d02085c155145520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "649d430a120140500a00eaa9d02007c11c145520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "749d4302120140500a00eaa952a007c15c14d020749d430a120140500a00eaa9d82007c11c105520"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "849d4302120140500a00eaa950a007c15c14d420"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "649d4302120140500a00eaa9d0a007c15c145420"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 20 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S113.C022
