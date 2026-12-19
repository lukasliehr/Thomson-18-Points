import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 241862 through 241954 of forest segment 118 (22 roots,
walk cost 1215). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S118.C025
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨1,hex% "12f710d15b60851c611140c6260f501678a0cd138a32076147349d4302120140540a00eaa89a2007c01c115008"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "749d4302020140540a00eaa8daa0b50052101788749d4302020140540a00eaa8daa0b40055804a98749d4302020140540a00eaa8daa0b50055804298849d4302020140540a00eaa8daa0b40055100b98"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "749d4302020140540a00eaa8daa0b40058101f88749d4302020140540a00eaa8daa0b50056100788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "849d4302020140540a00eaa8daa0bd0016100788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "849d4302020140540a00eaa8daa0bc000f901418"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "649d4302020140540a00eaa8daa0be000f800c18749d4302020140540a00eaa8daa0bc001f801818"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "849d430a120140540a00eaa89a8005c11d128520749d430a120140540a00eaa88a8005c11d168520"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "749d4302120140540a00eaa88a8005c15d168520"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨6,hex% "649d4302120140540a00eaa8daa007c10c115408749d4302120140540a00eaa8daa007c00c115c08849d4302120140540a00eaa89a0085c155129520849d4302120140540a00eaa89a8085c155128520849d4302120140540a00eaa89a0005c15d129520849d4302120140540a00eaa89a8005c15d128520"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "649d4302120140540a00eaa8daa007c01c115808"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨2,hex% "749d430a120140540a00eaa8daa003c11c100a18849d4302120140540a00eaa8daa007c11c115008"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 22 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S118.C025
