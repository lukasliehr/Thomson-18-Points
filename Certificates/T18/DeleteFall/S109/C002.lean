import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 223737 through 224452 of forest segment 109 (37 roots,
walk cost 1354). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S109.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1ffe69d410a023100540000e8a9007a2a01a5002b880456ad4c1813073ce131111020c77b1cd484a380971229029ba69d410a023100540000e8a9007a2a00a5002b88000000000000000000000000000000000000000000000001ffe49d410a023100540000e8a9007b2a01a5002b8818d589432812f339043863008106845ed494675918e129ce5c449d410a023100540000e8a9007b2a00a5002b88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "869d430a120100540800eaa9007b2a800f811c08869d4302020100540800eaa9007b2a816a805588869d430a020100540800eaa9007b2a813e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302120100540800eaa9007b2a800f815c08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "849d430a122100540800eaa9007a2a0684111f80849d430a023100560800eaa9007a2a0684112b808499410a023100560840eaa9007a2a068415aa80869d4302120100540800eaa9007b2a815e000788769d4302120100540800eaa9007b2a814a805588869d430a120100540800eaa9007b2a811e000788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "86994102122108540840eaa9007b2a05a8015580"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨5,hex% "8699410a023100540800eaa9007b2a05a8010f888699410a123100540800eaa9007b2a05a8010f808699410a122100540800eaa9007b2a05a8011f807699410a122108540800eaa9007b2a05a801178086994102122108540800eaa9007b2a05a8015780"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "76994102022108540840eaa9007b2a05aa015580"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨8,hex% "869d410a023100540800eaa9007b2a01a5002b88869d4102022108540840eaa9007b2a01aa015580869d410a022100540800eaa9007b2a01aa0117888699410a023100540800eaa9007b2a058580aa888699410a023100540800eaa9007b2a05a5002b888699410a023100560800eaa9007b2a058180aa888699410a023100560840eaa9007b2a058280aa086699410a023100560840ea09007b2a05aa80aa40"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "869d410a022100540800eaa9007b2a01b5002b88869d410a023100540800eaa9007b2a01ac000f88869d410a023100540800eaa9007b2a01ad000b88"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "769d410a022100540800eaa9007b2a01bc000f88"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨8,hex% "869d430a022100540800ea09007b2a013f80aa40869d430a023100540800eaa9007b2a012c000f88869d430a023100540800eaa9007b2a012d000b88869d430a023100540800ea09007b2a012f80aa40869d4302022100540800eaa9007b2a002f817408869d430a022100540800eaa9007b2a002b813508869d410a022100540800eaa9007b2a01ba001788769d410a022100540800eaa9007b2a01b8001f88"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append (single data9 hit9))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 37 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S109.C002
