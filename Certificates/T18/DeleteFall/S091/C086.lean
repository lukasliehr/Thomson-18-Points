import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 188125 through 188141 of forest segment 91 (4 roots,
walk cost 1205). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S091.C086
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "13fe4910502220140520a40e8289a02554555029520000000000000000000000000000000000000000000000001ffe4910502220140520a40e8289a025545550295000000000000000000000000000000000000000000000000013fe4910502220140520a40e8289a0255455502352014c43c0730d6481629685c229dc11c13123d8b32140134601034910502220140460a40e8289a0255455500352018a4444428d67819ed485c071ca1245301bd065b14d102f34e14910502220140440a40e8289a02c5455500b5200000000000000000000000000000000000000000000000023fe4910502220140440a40e8289a0295455500b5200000000000000000000000000000000000000000000000023fe4910102220140540a40e8289e02d445550235000000000000000000000000000000000000000000000000023fe4910102220140460a40e8289e025545550235000000000000000000000000000000000000000000000000023fe4810502220140520a40e8289a0255455502b5001002a6263b84d1b08b0c14f6880a418817456c794e91c0385294114502221140540a40e8288a82d5015404a5200000000000000000000000000000000000000000000000023fe4114502221140540a40e8288a82d5015404a5001e02a2263b0501ac8a0b92d6a222028c40b96c794e91c1ea6224114502221140540a40e8288a82d1415404a1200c34860a2bc111350e230eb435443080c7943158e07727e01f24114502221140540a40e8288a82d1015404a520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "54910502220140560a40e8289a02d5455502b520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64910502220140560a40e8289e02d54555023520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "84910502220140560a40e8289c02d54555027520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "44914502221140560a40e8288a82d5415406a520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S091.C086
