import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 173976 through 173976 of forest segment 84 (1 roots,
walk cost 450). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S084.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "13fe695410a020140500a00e829ca815420aa8195800000000000000000000000000000000000000000000000017fe695410a020140500a00e8298aa35420aa8195800e60446c6adc4796014092a714e95b14008e30321a223eeb863695410a020140500a00e8298aa15420aa819580000000000000000000000000000000000000000000000001bfe695410a020140500a00c8298aa35420aa819580000000000000000000000000000000000000000000000001bfe695410a020140500800e8298aa35420aa8195800cc711eb540b10b40712069429af3418b008914b823396590e0695410a020140500800e8298aa15420aa81958012232ca35020179e28731a42a4e3089cb890cf6819042a80960695410a020140400a00e8298aa15420aa81958006a419eb645b0224a201c2e521a04ad9033c4e29e2408da799b695410a020100500a00e8298aa15420aa81958022a1180b611a3725e8804e588ca74ad903102e0290f13602187691410a020140500a00e829ca815420aa8195801a32ac2860a20811e97194749ca38adc12300279a0a6a319ccc691410a020140500a00e8298aa15420aa8195800000000000000000000000000000000000000000000000023fe691410a020140500a00e8298a815420aa8195800000000000000000000000000000000000000000000000023fe295410a020140500a00e829ca815420aa8195800000000000000000000000000000000000000000000000023fe291410a020140500a00e829ca815420aa819580"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695410a020140500a00e829caa35420aa819588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S084.C042
