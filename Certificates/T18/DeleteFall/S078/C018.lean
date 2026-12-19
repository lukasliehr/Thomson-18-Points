import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 161213 through 161235 of forest segment 78 (8 roots,
walk cost 488). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S078.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "1a63a8717410c094440256f6280b8a02e125f0311a538eafc3e415c318022150540a00d70099401e0130100f90208798115b54e49c232144c645e8501693c0ce10c812b4a4986415c318022150540a00d70099401e0130100f8006d42de2018874b15171601205a3819c53bd0a1262c02ec25c9415c318022150140a00d70099401e0130100f80181311308ada5381031394f5b0024c541694ef43883819cf545415c318020150540a00d7009d401e0130100f8010e7a983110e9340b168560219f01b42e445272a98b1038e156415c318020150540a00d70099401e0130100f9020871811531ed49c232144b6452f4280b3c0ce10c812b47c65b415c318020150540a00d70099401e0130100f800000000000000000000000000000000000000000000000013fe415c30a022150540a00d7009d401e0130100f8006d42de2018874b15171601205a3819c53bd0a1262c02c54882415c30a022150540a00d7009c401e0130100f900000000000000000000000000000000000000000000000013fe415431a022050540a00d700dd001e0130100f800000000000000000000000000000000000000000000000017fe415431a020150540a00d700dd001e0130100f800000000000000000000000000000000000000000000000013fe415431a002150540a00d700dd001e0130100f80000000000000000000000000000000000000000000000001ffe4154312022150540a00d700dd001c0170101790"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8415c31a022150540a00d700dd40170134100790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6415c31a022150540a00d700dd401e0130100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8415c312022150540a00d700dd409c0150101f908415c312022150540a00d700dd401c0170101f907415c312022150540a00d700dd401e0170100f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "8415c21a022150540a00d700d9409d01a82017908415c21a022150540a00d700d9409c01a8201f908415c21a022150540a00d700d9409e01a8200f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S078.C018
