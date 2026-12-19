import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 213202 through 213211 of forest segment 104 (7 roots,
walk cost 1200). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "17fe69d450a020140540200e8288aa0da002b802518000000000000000000000000000000000000000000000001bfe69d450a020140440a00e8a88aa0c8002b8035180000000000000000000000000000000000000000000000023fe69d440a020140540a00e0a8ca80da002b8025080604ace52194180a2e7a1ac29c64081c9789aa62e264407e46769d440a020140540200e8a88aa0da002b8025180000000000000000000000000000000000000000000000023fe69d440a020140540200e8288aa0da002b80251812e1958f5448d0202712cd0501904344b89881725e329c3d99c69d440a020140540200e0a88aa0da002b8025180000000000000000000000000000000000000000000000023fe69d440a020140440a00e8a88aa0da002b8025080000000000000000000000000000000000000000000000023fe69d440a020140440200e8a88aa0da002b8025180000000000000000000000000000000000000000000000017fe695450a020140540a00e828ca80da002b8025180000000000000000000000000000000000000000000000023fe695450a020140540a00e828ca80da002b8024180000000000000000000000000000000000000000000000017fe49d450a020140540a00e8a8ca80c8002b8034180000000000000000000000000000000000000000000000017fe29d450a020140540a00e8a8ca80c8002b80341814b2a1af7412c2186101c510298b6a2114b84679ca120c3d95429d450a020140540200e8288aa0da002b8025180000000000000000000000000000000000000000000000023fe29d440a020140540a00e8a8ca80da002b8025080c70352f740a8205821a9710298b714226a21149c6433fa190529d440a020140540200e8a88aa0da002b8025180ee1160d3442f020891ad4c535106004121a2b7146f49ca1910295450a020140540a00e828ca80da002b802518"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d450a020140540a00e8a8caa0d8002a803598"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d450a020140540a00e8a8caa0da002b802518"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "869d450a020140540a00e8a8caa0da8029100b88769d450a020140540a00e8a8caa0d8002b803518"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d450a020140540a00e8a8caa0da000f902818"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d450a020140540a00e8a8caa0da002f802418"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d450a020140540a00e8a8caa0d8002f803418"⟩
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
end Thomson18.Deletion.Images.Fall.S104.C042
