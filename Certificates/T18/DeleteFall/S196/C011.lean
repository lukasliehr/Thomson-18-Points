import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 402388 through 402390 of forest segment 196 (3 roots,
walk cost 1034). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S196.C011
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨15,hex% "8603e297350c1ac453a830681cb520c262470244e50bc58c14499450a021108420e8128a900fa6804aa02909000e224e28c14f19985585a85a91009469701a623cec14479c46499450a021108420e8128a900fa6804aa021090067045ea6356e220a232430701a852d2c11a0329e240bf57464499450a021108420e8128a900fa6804aa0090901cd5882341d26515ec89200184b1811e74ad483098e68339c014994502020100400e8528a900fb6845aa0157001817286f59200889a72a0c93a58f2c56e008811a9a6823b78144994502020100400e8528a900fb6805aa01570002c70d480104b3c0d12bda92184f0c10d030e51a9c98afb78144994502020100400e8528a900fa6845aa0157001422bdcc8262859c811980d4adcd030f1520c279470205644864994502020100400e8128a900fa6845aa0157001072458a7ba0d498611140b7256a4340c3c60613ca32046a5994994502020100400e8128a900fa6841aa01570006b03a086b0f112824324af4340e5aa0613123092272bc5a814491450a021108420e8528a900fa6804aa02909008603e297350c1ac453a830681cb520c262470244e50be1347a491450a021108420e8128a900fa6804aa0290901211b5d061967520822bc110304d72d278990a195e48067f0b94914502021108420e8128a900fa6804aa02909004a2b9e6424f00c40b1b08d321ae0089052d2c78471395644864914502020100400e8528a900fb6805aa0157000e8232256b8cf0c0091286b6990a5b8022422963c233946a5994914502020100400e8528a900fb6805aa01170014559c49719e18022468d8829d2b185f1601ca8104d41ae3071489450a021108420e8128a900fa6804aa029090000000000000000000000000000000000000000000000001ffe489450a021108420e8128a900fa6804aa009090"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "64994502020108400e8528a900fb6845aa015700"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7499450a021100420e8528a900fb6845aa010308"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6499450a021108420e8528a900fa6805aa029090"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S196.C011
