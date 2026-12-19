import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 244062 through 244071 of forest segment 119 (7 roots,
walk cost 1213). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C018
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "cd40deb530b1238070a450401a68298b13c9149dc1195f203149d410a023140540a00e8a88a8342102a0123880000000000000000000000000000000000000000000000023fe49d410a023140540a00e8a88a8340102a0123880a38a1507882032ce44b1ae7b160088cd1b8a78920a4a37e1b649d410a023140540a00e8a88a8242102a0123880cc40d4e7b4f112c050a4904016c540cd13d31205c719409c3049d410a023140540a00e2a88a8342102a0123880000000000000000000000000000000000000000000000023fe49d410a023140540a00e2a88a8340102a0123880000000000000000000000000000000000000000000000023fe49d410a023140540a00e2a88a8302102a0123880a16c469511c078a0659d88714e97846b600448a9a682344d1649d410a023140500a00e8a88a8342102a0123880000000000000000000000000000000000000000000000023fe49d410a021140540a00e2a88a8342102a01238814f389ab2c031038692190c42a0668191205e258cae49e06831495410a023140540a00eaa88a8342102a01238812f291a80b8111c18a1196741a0a694248b0027b8e35a43dcc1495410a021140540a00eaa88a8342102a0123880000000000000000000000000000000000000000000000023fe48d410a023140540a00e2a88a8342102a01238814f215ab14011338e908d0c42a0668191204a773c4b1a75b95a09d410a023140540a00e8a88a8342102a012388"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "749d410a022140540a00eaa88a834211bd000b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "149d410a022140540a00eaa88a834211bc000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "749d410a022140540a00eaa88a834211ba001788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "649d430a023140560a00eaa88a8342102a012388"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "849d430a022148540a00eaa88a8342112a011780749d430a023140540a00eaa88a8342112a010788749d430a023140540a00eaa88a8342102a012788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C018
