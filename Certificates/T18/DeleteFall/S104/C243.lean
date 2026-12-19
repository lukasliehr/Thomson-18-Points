import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 215000 through 215010 of forest segment 104 (5 roots,
walk cost 467). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C243
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "22911890629a3701e1414eb8b0a74ac0a80c2e1350f2196f03f49d4502020140540a40e8a89aa09501029055800000000000000000000000000000000000000000000000023fe49d4502020140540840e8a89aa09501029055800000000000000000000000000000000000000000000000023fe49d4502020140440a40e8a89aa09501029055800000000000000000000000000000000000000000000000023fe49d440a021140540200e8a89aa05501841007880ab23446381838262a7a1c129c61726043096c8bd0d028a9486495450a021140540a00e8a8da805501841007880000000000000000000000000000000000000000000000023fe495450a021140540a00e8a8da805501801007880000000000000000000000000000000000000000000000023fe495450a021140540a00e8a8da80550104100788165609d04454d4986121c0f5300d43e293ac4680cae204b8c1e495450a020140540a00e8a8da201501941007980000000000000000000000000000000000000000000000023fe495450a020140540a00e8a8da201501941007880474154008cc97c5cc82da430ce50904d43e09701515b053177495450a020140500a00e8a8da205501141007980262a140110eb7b20d72623094e32190d139307a80b8b1ecd11495450a020140500a00e8a8da20150194100798"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "649d450a021140540a00e8a8daa0550184100798749d450a021140540a00e8a89a00550187929520"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "649d450a020140540a00e8a8daa0550194100798"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "649d4502020140540a40e8a8daa0d50102915580849d450a020140540a00e8a8daa0550190101798"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C243
