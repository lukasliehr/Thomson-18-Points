import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 284210 through 284213 of forest segment 138 (2 roots,
walk cost 350). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S138.C036
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1c34acf17b548208a1030d060171509c97a1a129e0620ca5477695430a022150140a00d2a8ca80160130100f901c349d716bd0a11025030d060151589a87a5c121a0728dd1454495430a022150540a00daa0ca80160130100f900508b8e048c25799a85118b7c0ee28403591a6409514b35f9aa495430a022150540a00daa0ca80160130100f800810392b628a3309e83b611004ae12d8a690674c50683e6653f495430a022150540a00daa0ca801601301007900070b12428cc26a22f72a0b284833b80269a095b1487c6bd045495430a022150540a00daa0ca80140134100f901e9804b1730eb428441980d63e2b0290681d226906570696924495430a022150540a00da20ca80160130100f900000000000000000000000000000000000000000000000023fe495430a022150540200daa0ca80160130100f900000000000000000000000000000000000000000000000017fe495430a022050540a00daa0ca80160134100f90023029c7418455922d6260f2840d20cee12d8a41a098be6753f495430a022050540a00daa0ca801601341007900000000000000000000000000000000000000000000000023fe495430a022050540a00daa0ca80140134100f901a349d5163d0e1102502cd0601488ac4d7a5c121a0728eabd22495430a002150540a00daa0ca80160130100f901a349d5163d0e1102502cd0601488ac4d7a5c121a0728eadd22495430a002050540a00daa0ca80160134100f90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6695430a022150540a00daa8ca80160134100f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "86954302022150540a00daa8ca8007c174102818"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S138.C036
