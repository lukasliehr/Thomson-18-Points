import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 277415 through 277788 of forest segment 135 (39 roots,
walk cost 2457). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S135.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨23,hex% "6e78564028504c50c698e5321f0191aa394220322972ebc44569d4302120150140a00caa88aa02d01481017800000000000000000000000000000000000000000000000023fe69d4302120150140a00caa882a02d01481017801860a900208a75ba2f6a603284861c4ee135104ac0a7b089c4f69d4302120150140200caa88aa007c00c115c080000000000000000000000000000000000000000000000023fe69d4302120150140200caa88aa007c00c105c080000000000000000000000000000000000000000000000023fe69d4302120150140200c2a88aa007c00c105c08000000000000000000000000000000000000000000000001ffe69d4302020150540a00c2a8ca80bc001780181808f5190008ca95c18e89da219a04094ef4344e4c5405b360c1069d4202020150540a00ca288aa0bc01a84017901603349072a25604e31250f4b00b71e2a104af43483340b3c5369d4202020150540a00c2288aa0bc01a84017900000000000000000000000000000000000000000000000023fe69c4302120150140a00caa88aa02d01481017800000000000000000000000000000000000000000000000023fe6954302120150140a00caa88aa02d01481017800000000000000000000000000000000000000000000000017fe6954302020150140a00caa8caa0b4005a1017800000000000000000000000000000000000000000000000017fe6954302020150140a00caa8ca80b4005a1017800000000000000000000000000000000000000000000000023fe6954302020150140a00caa8ca80b4001a1017800000000000000000000000000000000000000000000000017fe6954302020150140a00caa8ca80b40017801a1812411d6f6c1ca40c25030d102989589a889dc1240cf28fb80426954202020150540a00ca288aa0bc01a84017900000000000000000000000000000000000000000000000023fe6954202020150540a00ca288aa09c01a8401790203418916adca7a4e01142c644e95814833cae13603090c398b6954202020150540a00ca208aa0bc01a84017900405b5262848a1bd8e8222708cc4715e86880c5a4f15407c05d49d4302020150540a00caa8ca80bc001780181816230df1638f00a8092a08d621aa02e262092f185d0394b593749d4302020150540a00caa8c880ba0054200b901648a4e50186c53608709e17942332227711aa6412202dab55a49d4302020150540a00caa0ca80b40017801a18000000000000000000000000000000000000000000000001ffe49d4302020150540a00c2a8ca80bc001780181812f22c4e622238014129ccd49e0c02dc58a8411bd0d2195851b49d4302020150140a00caa8ca80b40017801a180eb6a4a218506731ea89200184a779a04726286896c5016e54749d4202020150540a00c228ca80be01a8400f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d430a020150540a00caa8caa09c001a101788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d430a020150540a00caa8caa09c001e100788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "769d4202020150540a00ca28caa0bd01a8401790869d4202020150540a00ca28caa0b501a8405790869d4302020150540a00caa8caa03d0160101790869d430a020150540a00caa8caa09d0007801618869d430a020150540200caa8ca209f0007901528"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4202020150540a00ca28caa0bc01a8401f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "669d4202020150540a00ca28caa0be01a8400f90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d4302020150540a00caa8c8a0be0054200f90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "869d4302020150540a00caa8caa0b50052101788"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "669d4302020150540a00caa8caa0b4005a101788"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "869d4302020150540a00caa8caa0b4005d100b88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "669d4302020150540a00caa8caa0bc0017801a18"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "869d4302020150540a00caa8caa0bc001d100b88"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "769d4302020150540a00caa8caa0be0007800e18"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨2,hex% "869d4302120150540a00caa8caa005c01d115808769d4302020150540a00caa8caa0be000f800c18"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨4,hex% "869d430a120150540a00caa8caa003c11c100a18769d4302120150540a00caa8caa007c00c115c08869d430a120150540a00caa8caa007c00c111c08769d4302120150540a00caa8c8a005c15d105420"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨9,hex% "869dc10a021150540a00caa84aa0d2002d100b88869d4302120150540a00caa8caa0a50052101788669d4302120150540a00caa8caa02d0148101790869d430a120150540a00caa8caa08d0007901418869d4302120150540a00caa8caa08d0150101790769d4302120150540a00caa8caa00d0158101790869d4302120150540a00caa8caa00fc118115008869d430a120150540a00caa8caa007011c100790869d430a120150540200caa8ca2007c11c101530"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨5,hex% "769dc10a020150540a00caa84aa0dc000f801c18769dc10a020150540a00caa84aa0d8003c100f88769dc10a020150540a00caa84aa0da002c100f88869dc10a020150540a00caa84aa0da002d100b88869dc10a021150540a00caa84aa0d2002c100f88"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨3,hex% "769dc30a020150540a00caa84aa09e000f800c18769dc30a020150540a00caa84aa01e0130100f90769dc30a020150540a00caa84aa0160134100f90"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append (single data16 hit16)))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 39 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S135.C024
