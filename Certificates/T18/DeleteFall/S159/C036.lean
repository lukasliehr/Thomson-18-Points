import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 327119 through 327278 of forest segment 159 (12 roots,
walk cost 2362). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S159.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "23fe785811202114052080aa8559410c1045400aa10000000000000000000000000000000000000000000000001bfe719c10a02114852080aa85554122404a8104a1018203d0e394c30adb04aa24091cc2c4c21b569501103be1e59e7198118021148520a0aa054541270005a0068180000000000000000000000000000000000000000000000023fe7198118021148520a0aa054541270005a0048181868bc2e21c0d1416919548799cc444a12015012c676a7d71947198118021148520a0a8855141270005a0068180000000000000000000000000000000000000000000000023fe7198118021148520a02a054541270005a0068180000000000000000000000000000000000000000000000017fe719811802114852080aa055541270005a0068180000000000000000000000000000000000000000000000023fe7198118001148520a0aa054541270005a006818000000000000000000000000000000000000000000000001bfe711c11a02114852080aa85554122404a8104a100000000000000000000000000000000000000000000000017fe519c11a02114852080aa85554122404a8104a10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7719c11a021148520a0aa85554122404a8114a10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "7719811a021148520a0aa85554120404a8155a108719811a021148520a0aa8555412740112005a18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "8719811a021148520a0aa855541270011a007818"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6719811a021148520a0aa855541270015a006818"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8719811a021148520a0aa855541274011a005818"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7719811a021148520a0aa855541274015a004818"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "87998112120148520a0aa8555412d40454050508"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "8711c112020140520a0aa855d41495015505e0108719811a121148520a0aa8555412700158006818"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "8791c112020140520a0aa855d41685015504a81077958112021140520a0aa855d414c1055400aa10"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 12 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S159.C036
