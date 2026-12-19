import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 188668 through 188672 of forest segment 92 (3 roots,
walk cost 183). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S092.C049
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "1ffe495450a221140560200e8289a0055c0a5201428000000000000000000000000000000000000000000000001bfe495450a221140540a00e8288a80d1c4a42221081453922e7b50c4986112c106816c520513a5e6838a3205ee027495450a221140540a00e8288a80d1c4842225081453922e7b50c4986112c106816c520513a5e6838a320591d52495450a221140540a00e8288a80d1c4842221080000000000000000000000000000000000000000000000023fe495450a221140540a00e8288a80d1c48022250802853c8c32ce370a2968205285c71b14f2412b0350688bf6c14495450a221140540a00e8288a8095c4a422250816c144a01852681ded429c471ca12422248cc86816f530dbc87495450a221140540a00e8288a8095c4a422240816a0c486395a0709e940e0c704a74823020d6c534467a34406c495450a221140540a00e8288a8095c4a42221080274b88a12d0579a2c801a328cee0914c7a6064340b8893b02c495450a221140540a00e8288a8091c4a42225081612980f68e02444e9229cc325815822221cae78d488356548d495440a221140560200e8289a0055c2a50094281612980f68e02444e9229cc325815822221cae78d48834ff9b0495440a221140560200e8289a0055c0a5009428164080f129868641aa13dc96184129e24021aa5c1237b86b48c495440a221140520a00e8289a0055c2a50094280274b86b2a8c26a230601e42902e38d8a79a09581a888814481495410a221140540a00e8288a8095c4a42225080274b88a12d0579a2c801a328cee0914c7a6064340b88a7fcc1495410a221140540a00e8288a8091c4a422250814640a2e4b4ac0ac072406f6880c520d15bc9048c2e3979190d495410a221140500a00e8288a8095c4a4222508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8495450a221140560a00e8289a00d5c2a52014287495450a221140560a00e8288a80d5c4a4222508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8495450a221140560a00e8289a00d5c2a5009428"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S092.C049
