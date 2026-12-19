import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 244714 through 244717 of forest segment 119 (2 roots,
walk cost 135). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S119.C070
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1cf114f18312d520811980b62e1142807499a27146f20488811699410a022140500a00eaa8ca82da0025002b881e81158e3c4300248b1994d5222c03481341627146f49c4e887699410a022140500a00eaa8ca829a0025002b8822c3914e6bd101ac06114298a14c5c0cd025e4138e30969a848699410a022140500a00eaa8ca829a0021102b880714c14e78082395013316d8396c0082d794e332628228a548f699410a022140500a00eaa88a82da0025002b8804763881301637a229829a528cee0bd2221a0b035116295803a699410a022140500a00e2a8ca82da0025002b8804763881301637a229829a528cee0bd2221a0b0351162b39ce6699410a022140500a00e2a8ca82d20025002b8804763881301637a229829a528cee0bd2221a0b0351162bd74e5699410a022140500a00e2a8ca02da0025002b8802763865301627a229829a428cee0bd2221a0b601a88abd6ce5699410a022140500a00e228ca82da0025002b881d12058f8352a42cc3388a082d91534c849c650bc82703bbd9d699410a022040500a00e2a8ca82da0025002b8822c3914e6bd101ac06114298a14c5c0cd025e4138e309721886699400a022140500a00eaa8ca82da0025002b881cd3916f4c1111b0061142a42991819a05a5e4138e30955e073691410a022140540200eaa8ca82da0025002b8822c3914e6bd101ac06114298a14c5c0cd025e4138e30942144f691410a022140500a00eaa8ca82da0025002b881cd28d516410f2240609c4b6291182c0d3244479dc119571cd2499410a022140500a00e2a8ca82da0025002b881ac3914e4c1111ac061142f4280c8c0cd5a5e4138e3097d4c2b299410a022140540200eaa8ca82da0025002b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "6699410a022140540a00eaa8ca82da0025102b888699410a022140540a00eaa8ca82de000d100b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S119.C070
