import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 248314 through 248329 of forest segment 121 (5 roots,
walk cost 1195). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S121.C010
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "23fe49d431a022040540a00e8a89a001701340007900000000000000000000000000000000000000000000000023fe49d431a022040500a00e8a8da001701340007900000000000000000000000000000000000000000000000023fe49d411a022040540a00e8a89a00960114100f800000000000000000000000000000000000000000000000023fe49d411a022040500a00e8a8da00960114100f800051a1af62c510c0c44a8ee419806ad421b825811e93c66e27e49d411a022040500a00e8a89a001701341007900000000000000000000000000000000000000000000000023fe09d431a022040540a00e8a8da001701340007900000000000000000000000000000000000000000000000023fe09d431a022040540a00e8a8da001701141007900000000000000000000000000000000000000000000000023fe09d421a022040540a00eaa8da001701340007900000000000000000000000000000000000000000000000023fe09d411a022040540a00e8a8da00960114100f801a51a160638510c0c44a8ef4180a8ada21b825811e93b116a7e09d411a022040540a00e8a89a001701341007900ac33c445016181e286a5c329dc11c12b110cf8b00d42b7f0e6095421a022040540a00eaa8da00170134100790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "449d431a022140540a00eaa8da00170134100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "749d431a022140540a00eaa8da00960114100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "849d421a023140540a00ea28da009681a8400b90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "849d431a023140540a00ea08da009680aa400b90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "749d431a023140540a00ea08da009600aa400f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S121.C010
