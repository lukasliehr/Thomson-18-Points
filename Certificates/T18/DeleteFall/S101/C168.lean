import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 208709 through 208749 of forest segment 101 (7 roots,
walk cost 591). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C168
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "17fe4910502120148540a40e8a842a37805a80455801616bd0450e0289d86038a93a5c27962b034c40b14880f924794910102120148540a40e8a842a37805a8045580000000000000000000000000000000000000000000000001ffe4910102120148540a40c8a842a37805a804558002d40e0522c1113cee624ca434c480d4013ca162dc78a6c11124910102120148540a40a8a842a37805a804558004d292081bc110accc728e943543810c2030257b9713a7455964910102120148540a4068a842a37805a80455800000000000000000000000000000000000000000000000023fe4910102120148540840e8a842a37805a804558004f611a101c6e5c55041526312086bce508d401393162c40d494910102120148440a40e8a842a37805a8045580000000000000000000000000000000000000000000000001ffe4910102120140540a40e8a842a37805a80455800b13810a1bc8e0b4cc8096980d483102c035e58a5623bac519a4910102020148540a40e8a842a37805a80455800000000000000000000000000000000000000000000000023fe4110102120148540a40e8a842a37805a80555001a3540a760620791c912d064b8e58ac4f2058069a03520611960910102120148540a40e8a842a37805a8045580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "649d4702120140540a00e8a842a368114a005788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "849d4702120148540a00e8a842a3681143805508"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d4702120148540a00e8a842a3681142805588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "84910502120148560a40e8a842a37815a8055500749d4702120148540a40e8a842a2680155829030"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "64910502120148540a40e8a842a37815a8055580"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "84914502120148560a40e8a842a37815a8015500"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C168
