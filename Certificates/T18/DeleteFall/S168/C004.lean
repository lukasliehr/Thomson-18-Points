import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 344555 through 346107 of forest segment 168 (14 roots,
walk cost 794). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S168.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "af6ac4020c28339514b20720606789c51a0078ad4d4b04051f6998102128140420c01e01b4a055405a80155001e13c44e800a86992b5118372e2c384832a1e64880d82bde090495c312328150000401e01b428274014b00158800000000000000000000000000000000000000020168202a3ff495c312328150000401e01b428274005b00158800000000000000000000000000000000000000020168202a3ff495c312328150000401e01b428274004b00158800000000000000000000000000000000000000020168202a3ff495c310328150000401e01b428274005b001588"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "4495c312328150400401e01b428374015b0015888491c112328158420c01e01b42837405a8015500841d0702328150400801e01ab8076a0155210b88841d4702328150400401e01ab8076a015b001588841d4702328150400400e01ab8076a015b0015c8861d450a229150420801601ab8072a01a9000bc8"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76998102128148420c01e01b4a855505a8055500"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769dc10a029140420801601b4a855501a9000bc8"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "8695c10a028140400c01e01b4a875500ab019508869dc302128140400c01e01b4a8555014b005508769dc302128140400801601b4a8555015d000bc8"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8695c10a029140420801601b4a875501a9000bc8"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "8691c10a029150420801601b4a835505a8010bc8869dc10a029150420801601b4a815501a9000bc8"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S168.C004
