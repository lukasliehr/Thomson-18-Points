import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 340133 through 340138 of forest segment 166 (5 roots,
walk cost 413). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S166.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "11089d60511e3709a6485857c127285ab1c5c402906133d8086519450a021148520a8ab2141d022a0404504a200ce89d20505e280d88591a579d300946b691d1008c8533d8086519450a021140520a8ab81495022a0404514a200000000000000000000000000000000000000000000000013fe519450a021140520a8ab21495022a0404514a200000000000000000000000000000000000000000000000013fe519450a021140520a8ab2141d022a0404514a200000000000000000000000000000000000000000000000023fe519450a021140520a8ab2141d022a0404510a2014522cce3a42f04071135882190c105d15016d83ca349cdb465518450a021148520a8ab8149d022a0404504a2018009c705448d2b8c85bc49530464446b011c53a5a17c11b04b518450a021148520a8ab2149d022a0404504a202001ac2e3bc514b145434864454c119c538d60205e96c06bd7c518450a021148520a8ab2148d022a0404504a200000000000000000000000000000000000000000000000023fe518450a02114852088ab8149d022a0404504a2010509d7053c8e0344c1c4c913148311ab045c18246579d1b04b518450a021140520a8ab8149d022a0404514a200a91ad0e3b44c044900bd463104c521c183560895e919c6bd7c518450a021140520a8ab8149d022a0404514a001460acee43c500448c1b4a93214c111d102db00946979c6882e518450a021140520a8ab2149d022a0404514a2020c8a8a2321a970de4381617c4a74c02e4286b690cc00a6f0ef518450a021140520a8ab2149d022a0404514a0008e8a8e2301a3625702a1e17903049cae309ab1c50c02a6f0ef518450a021140520a8ab2148d022a0404514a200000000000000000000000000000000000000000000000023fe509450a021140520a8ab21495022a0404514a20"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "7511440a021148520a8aaa048d026aa6a0614a208511440a021148520a8aaa04ad426a86a0608150"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8519450a021148520a8aba14a9422a040454a820"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6519450a021148520a8aba149d022a0404514a20"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7519450a021148520a8aba149d022a214a004828"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S166.C024
