import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 153782 through 153787 of forest segment 75 (5 roots,
walk cost 1410). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "ce58e01289876a229791402b4703a5e121911589ca60032c7a61d450a020140540a00d70145422a81a80017881015348f83927118650317102d8a7082f4c506234a780cd34ea61d450a020140540a00d70105422a81a80017880000000000000000000000000000000000000000000000023fe61d450a020140540a00d70105422a81280017880000000000000000000000000000000000000000000000017fe61d450a020140440a00d70145422a81a800178804832a23024303bdab715846a0c32848e540ef101914ae8212061d410a020140540a00d70145422a81a800178806a0b1e402c514b50e818e540da43395039422032297ac578f260d450a020140540a00d70145422a81a80017880000000000000000000000000000000000000000000000023fe41d450a020140540a00d70145432a01a80017880000000000000000000000000000000000000000000000017fe21d450a020140540a00d70145432a01a80017880a4889e66858058e09521c7795a15a4e32080c8c0ce5205995e21d450a020140540a00d70145422a81a80017880000000000000000000000000000000000000000000000023fe21d450a020140540a00d70145422a81280017880000000000000000000000000000000000000000000000023fe01d450a020140540a00d70145432a01a8001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "661d450a020140540a00d70145432a81b8001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "761d450a020140540a00d70145432a81be000788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "661d450a020140540a00d70145432a81ba001788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "861d450a020140540a00d70145432a81ba801588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "561d470a021140540a00d70145432a802a812588"⟩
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
end Thomson18.Deletion.Images.Fall.S075.C022
