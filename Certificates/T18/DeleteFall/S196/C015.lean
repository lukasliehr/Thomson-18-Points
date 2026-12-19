import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 402408 through 402493 of forest segment 196 (17 roots,
walk cost 1094). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S196.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "74954702020100400e8528a900fb78412b0155087491450a021100420e8528a900fa7805ab023090"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491451a021100420e8528a900fa6802b015ab00"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "8499451a021108420e85288100fb6805aa002a608495471a021100400e8528a900fb6802a0112f007495451a021100420e8528a900fb6802a011ab008491451a021108420e8528a900fb6802a015aa00"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8499451a021100420e85288100fb6805ab002a60"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "849d471a020100400e8528a900fb68002b013508749d451a020100400e8528a900fb6801b5002b08849d451a020100400e8528a900fb6801aa011708"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "749d4712020100400e8528a900fb68002b017508"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "849d4712120100400e85288100fb68015f002a60"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨4,hex% "7495451a020100400e8528a900fb7801aa0117088491451a021100420e85288100fb7805ab002a608491451a021108420e85288100fb7805aa002a60849d4712120108400e85288100fb680157002a60"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 17 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S196.C015
