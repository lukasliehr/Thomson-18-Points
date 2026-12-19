import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 33750 through 33777 of forest segment 16 (15 roots,
walk cost 2071). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S016.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "23fe6998502120108500a40a0070aa11545a80155400000000000000000000000000000000000000000000000023fe6998502120108500a40a0064aa41545a80155400000000000000000000000000000000000000000000000023fe6990502120108500a40a4064aa41544a80155400000000000000000000000000000000000000000000000023fe6990502120108500a40a0064aa41545a80155400000000000000000000000000000000000000000000000023fe6990502020108520a40a4064aa41544aa0455000000000000000000000000000000000000000000000000023fe6988502020108520a40a4070aa41544aa0455000000000000000000000000000000000000000000000000023fe6988502020108520a40a4070aa11544aa0455000000000000000000000000000000000000000000000000023fe6988502020108520a40a4064aa41544aa0455000000000000000000000000000000000000000000000000017fe2994502120108500a40a0074aa51545a80055c00000000000000000000000000000000000000000000000023fe2990502120108500a40a0074aa51545a8015540"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "86998502120108520a40a4074aa51545a8055500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "16998502120108500a40a4074aa51545a8055540"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "7699c502120108500a40a0074aa51545a80155c08699c502120108500a40a4074aa51545a801554086998502120108500a40a0074aa51545a80555c0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8699c50a120108500a40a0074aa51545a80115c08699c502120108500a00a0074aa51545a80157c0"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "1699c50a120108500a00a0074aa51545a80117c0"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8699c50a121108500a00a0074aa51545a80107c0"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8699c50a121100500a00a0074aa51545a8010fc0"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨2,hex% "8699c50a121100520a00a0074aa51545a8010bc08699c50a021100500a00a0074aa51545a8010fc8"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7699c50a021100520a00a0074aa51545a8010bc8"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "86998502021108520a40a4074aa51545aa055400"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "56998502020108520a40a4074aa51545aa055500"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append (single data10 hit10)))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 15 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S016.C000
