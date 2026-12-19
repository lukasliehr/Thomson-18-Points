import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 402498 through 402719 of forest segment 196 (19 roots,
walk cost 1796). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S196.C017
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨3,hex% "23fe495450a020100400e0508a9501503c12f04d0200000000000000000000000000000000000000000000000023fe491450a021100420e0508a950150361ab04d0200000000000000000000000000000000000000000000000023fe491450a021100420e0508a9501501e1ab04d020"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "84954712021000400e8128a900fb78012f03548084954712020100400e8528a900fb78002b0175087495451a020100400e8528a900fb7801b5002b08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "849d4702120100400e0508a99a1503ea80215f008495c712020100400e8528a900fb70012b015508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8499450a020108400e0508a9da1503e5aa01170084990502120108400e0508a9da1503e5a805570084990502121108420e0508a9da1503e5a8055400"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7499450a021108420e0508a9521503e5aa04d020"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "7499450a021108420e0508a9501503e5aa04d0a0"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7499450a021100420e0508a9521503e5ab04d020"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "749d450a021100420e0508a9521503e1ab04d020"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "749d470a021100400e0508a9521503e12f04d020"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "749d4702120100400e0508a9501503e15f04d0a0"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "749d4702120108400e0508a9521503e15704d020"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨3,hex% "849d450a028140500e0528a95210d5011714d0208489450a029148520e0528a95012d504c010d0a8749d4702120108400e0508a9501503e15704d0a0"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "749d450a028140500e0528a95010d5011714d0a0"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 19 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S196.C017
