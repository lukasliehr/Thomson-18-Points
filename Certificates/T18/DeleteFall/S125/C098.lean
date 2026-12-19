import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 257814 through 257842 of forest segment 125 (9 roots,
walk cost 851). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C098
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "ec6a9115bcae2186102450601487c16e1362649ca120e24428695c30a021140540a00f2084a8015c02510aa40207401691bc4e0b4b13118a24548305a063e03289693ba1b41b691c30a021140540a00fa004aa015c12410aa4022b501c923cb00b04d30ce88a14d21a0f600234ac453bb7f035691c30a021140540a00f2084aa015c12410aa400073448b615a1709e34412a708a74ad8008e0f53486445fe914691c30a021140540a00f2084a8015c02510aa40229401870b44e1bc9051566890c85342383d80114e95b9e542f615c30a021140540a00fa004aa015c12410aa401e5589cc344300286921d0d5222d031e62044b80cae49e97cf2615c30a021140540a00f2084a8015c02510aa400000000000000000000000000000000000000000000000023fe491c30a021140540a00fa004aa015c12410aa40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8695c30a020140540a00faa84aa015c1251114088695c30a020140540a00faa84aa015c0251134088695c10a020140540a00faa84aa0dd0007801618"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8695c30a021140540a00faa84aa005c125102818"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7695c30a021140540a00f8284aa015c12514a840"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695c30a021140540a00f8084aa015c12514aa40"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6695c30a021140540a00fa084aa015c12510aa40"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "8695c30a020140540a00faa84aa005c1351028188695c302020140540a00faa84aa015c035117008"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S125.C098
