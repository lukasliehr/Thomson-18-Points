import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 175370 through 175532 of forest segment 85 (36 roots,
walk cost 2466). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C089
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "8d49c23401c58aa0b7998239469804867adc2445806a85101f69d470a221140500200e82980a0168454200b9000f2a9032096181a2d61dc929e0120d2e034467ad8a4476ed5d69d470a221140500200e82980a0128454200b901e0495905448d1b8474182b532264340b78c82724e50c1aa19b69d470a221140400200e82980a0168454200b9018142e0e6bce9308a3028910354c5c5c243d272848680f1f01f69d470a020140500a00e829c80017c1340055201e449d716c1ca414610184c62a29581a879dc2340a120ebbcef49d4702220140500a00e828caa01c01701007900000000000000000000000000000000000000000000000023fe49d4702220140500a00e828caa0120154100b901a138e0e4c50c1180b2a88f5340c8a0825a5e6185c7814be14949d4702220140500a00e828ca201e0170100790161321f16c18a394440246e629a05a628138ef3102580d66cce49d4702220140500a00e828ca201a0170100f900000000000000000000000000000000000000000000000023fe49d4702220140500a00e828ca201a0150100f900c428a0e3b42c02c715212f2340c520c3089717c0ae49c6f58849d4702200140500a00e828caa01e0170100f800000000000000000000000000000000000000000000000023fe49d4702200140500a00e828caa0160170100f80203485af3c50c1280b218ae545806a0867a56208e07715efde949d4702200140500a00e828ca201e0170100f8016d624241954689e08709e03942383e29710c85316268390e4049d4702200140500a00e828c8a01e0170100f800000000000000000000000000000000000000000000000023fe49d4702200140500200e828caa01e0170100f800000000000000000000000000000000000000000000000023fe49d4502220140500a00e828caa0920154100b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "869d4702220140500a00e829caa095c105115408869d4702220140500a00e829caa015c170101518869d4702220140500a00e829caa015c161105508869d4702220140500a00e829c82015c175105520869d4702220140500a00e829caa005c155112818769d470a220140500a00e829c82015c135105520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨6,hex% "669d470a220140500a00e829c02017c134145520669d470a220140500a00e829c0a017c134145420869d4702220140500a00e829caa017c124115408869d4702221140520a00e829c0a095c154045420869d4702220140500a00e829caa0948155100b90869d4702220140500a00e829c82095c155105520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d470a220140500a00e829c82017c134105520"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "169d470a220140500a00e829caa0168134100b90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "869d4702220140500a00e829caa007c154112818669d470a220140500a00e829caa0160134100f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d4702220140500a00e829c02017c174145520"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d4702220140500a00e829c82017c174105520"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "669d4702220140500a00e829caa0168174100b90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "869d4702220140500a00e829caa0968154100b90669d4702220140500a00e829caa0160174100f90"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "469d4702220140500a00e829caa0960154100f90"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨3,hex% "869d470a221140500a00e829c820968055200b90769d470a221140500a00e829c0a0968454200b90869d4702221140500a00e829caa0968154000b90"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨4,hex% "869d4702220140500a00e829c8201fc170105520769d470a220140500a00e829caa01e0130100f90869d470a221140500a00e829caa096000b900518769d470a221140500a00e829c820960055200f90"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "869d4702220140500a00e829caa01e8170100b90"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "169d4702220140500a00e829caa01e0170100f90"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨2,hex% "669d4702220140500a00e829caa01d0170101790869d4702220140500a00e829caa01c0170101f90"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨1,hex% "769d4702220140500a00e829caa01d4170101590"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨2,hex% "769d470a220140500a00e829c0a09e8454200b90769d470a220140500a00e829ca209e0015200f90"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append (single data16 hit16)))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 36 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S085.C089
