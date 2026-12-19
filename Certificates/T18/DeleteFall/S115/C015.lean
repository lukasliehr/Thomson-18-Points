import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 235839 through 235852 of forest segment 115 (7 roots,
walk cost 1365). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨20,hex% "17fe6998102020148540a40eaa80aa0d40455810a100447b4d1505c05c1832a507619e9714eb1040d1c091522de9a96998102020148540a40aaa80aa0d40455810a102091a1b10bcc23808b2a98e6454068482838e9195e859a949b06998102020148540a406aa80aa0d40455810a100000000000000000000000000000000000000000000000013fe6990102020148540a40eaa84aa0d40455810a100000000000000000000000000000000000000000000000017fe6990102020148540a40eaa04aa2d40155810a101c07ad81334b12406942847419f1535c220c0b49ca164213d9b6990102020148540a406aa84aa0d40455810a100000000000000000000000000000000000000000000000017fe6918102020148540a40eaa04aa2d40155810a100000000000000000000000000000000000000000000000023fe6918102020148540a40aaa04aa2d40455810a1016160dc52280f140f1321a92190d0be2a008a362dc7825fb4a56918102020148540a00eaa04aa2d40155810a1020101da548ccf43a2b1114c2c5066808159dc96094383d375c16908102020148540a40eaa04aa2d40455810a100000000000000000000000000000000000000000000000023fe6118102020148540a40eaa04aa2d40555010a102257054402cd03bd09609a38a0cf08d4d214e98300272e134284998102020148540a40eaa04aa2d40155810a102096200e0bcc33b48b2aa220c54c33c82838e9195005b594d9e4998102020148540a40eaa00aa2d40155810a1012f1b42b62a04881c2418e53a60572d8a88c22021e4699005084998102020148540a40aaa04aa2d40155810a100af2344b61a01881c3521273a60572d830880a8bc8d419d0cb74998102020148540a00eaa04aa2d40155810a1020178da63ac5103889520ac445e6681432096c095c981ec74802998102020148540a40eaa84aa0d40455810a101e56a170238ec328201a4510322a7a1a61392782c612913c9c02998102020148540a40eaa80aa0d40455810a1020178da63ac5103889520ac445e6681432096c095c981e118a52998102020148540a40aaa84aa0d40455810a100000000000000000000000000000000000000000000000023fe2990102020148540a40eaa84aa0d40455810a10120535c1320af24071131672190d7082f8a80b49ca3642e4c630998102020148540a40eaa84aa2d40155810a10"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "76998102020148560a40eaa84aa2540555050a10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76998102020140560a40eaa84aa2540555050a90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "56998102120148560a40eaa848a2d40555005420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "86998102120148540a40eaa84aa254055585081086998102120148540a40eaa84aa2d40155854008"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "76998102020148540a40eaa84aa2540555850a10"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "66998102020148540a40eaa84aa2d40555810a10"⟩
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
end Thomson18.Deletion.Images.Fall.S115.C015
