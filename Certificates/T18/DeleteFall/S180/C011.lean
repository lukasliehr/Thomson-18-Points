import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 369212 through 370421 of forest segment 180 (56 roots,
walk cost 2310). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S180.C011
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "1cb119877a50588e002054d39571036015258e40ccf1110ddb0611c10a221150020801e95100da5405a8010b801308840b5306d13906794e47c0664298b89424101277345a41949d4702328150400e01e050da082481481015101c740d516b1e6494440ac10601315a84d3be08311c5187c2c0a49d4702328140400e01e850da0825814810151002a2b0e301049339717b60820466138b0401a77a9898aea383b49d4702328140400e01e050da082581481015101ea130d1839682a42321c0d62e2a039303204d38c8f287f7829495c10a221150000801e95100da7401a9000b880000000000000000000000000000000000000000000000023fe491c50a221150420801e85100da7004a8010388"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨10,hex% "849d4502228158400e01e850da08d50143005508849d4502228150420e01e850da085501831155007499450a228150400e01e850da0aca008510ab087499450a228150400e01e850da0ac8009510ab088499450a228150400e01e850da0ac8001510ab188499050a228150400e01e850da0aca855000ab1084990502228150420e01e850da0ac1855500aa108498450a229150420e01e8505a0a5585c025011084994502228158400e01e850da0ad5005501430884980502228158420e01e8505a0ad505c0215508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "749d4702328150400e01e850da08a58055004118649d4702328150400e01e850da08258148105510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨5,hex% "7691c10a021140420c01e95100df5505a1002b088691c10a021140420c01e95100df4105ab00aa107691c10a021140420c01e95100df0505ab04a8108691c10a021140420c01e95100df4505ab00a81086918102120148420c01e95100df5505a8055500"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "8491c10a021140420c01e95100df2505ab04a8108695c30a021140420c01e95100df05012b04a8108695c10a020140400c01e95100df0501bf04a8108695c10a021140400c01e95100df0501af04a8107695c10a021140420c01e95100df5501a1002b08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨6,hex% "8691c102320158420c01e95100db5405a801550086918102320158420c01e95100db5405a80555008495c10a221150420c01e95100d85406c811ab007691c10a221150420c01e95100d854068815ab00869dc10a021150420801e95100d95501a9000b888699c10a021150420801e95100d95505a8010b88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "7691c10a221150420c01e95100db5405a1002b087691c10a221150420801e95100db5405a8010b88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "6695c102220150420c01e95100db5401ab015500"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7695c10a221150420c01e95100db5401a1002b08"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "7695c302320150400801e95100db54015d000b888695c302220150400801e95100db54017d000b887695c302220150400c01e95100db54012b015508"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨3,hex% "7495c102220150420c01e95100db7401ab0155006491c102320158420c01e95100db7405a80155007695c302320150400c01e95100db54014b005508"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "6495c10a221150420801e95100db7401a9000b88"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨3,hex% "8495c302320150400801e95100db74015d000b887495c10a220150400801e95100db7401bd000b887495c10a221150400801e95100db7401ad000b88"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨3,hex% "8491c50a221150420c01e95100db70058100ab088491c50a221150420c01e95100db7005a1002b086491c50a221150420801e95100db7005a8010b88"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨3,hex% "8495c70a020100400c01e95145440376e0013f007491c50a021100420c01e95145440376e005ab008495c702320150400801e95100db70015d000b88"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "76998502120108420c01e95145440375a8055500"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨2,hex% "8699c502120100400c01e95145440375a8015f007699c502120108400c01e95145440375a8015700"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "6699c50a021100420c01e951454403758100ab08"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨2,hex% "7491450a029140420e01e15145452026e015ab007699c50a021100420c01e951454403758300aa08"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨2,hex% "769dc50a028140400e01e15145452020ab0195087699c50a029140420e01e151454520258100ab08"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append (single data18 hit18)))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 56 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S180.C011
