import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 214808 through 214809 of forest segment 104 (2 roots,
walk cost 187). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S104.C202
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "16a6a0a31112c819e7885c019ca17a2304b8866a98b100a746b499450a021140140a00e888da8296000b902a480000000000000000000000000000000000000000000000017fe499450a021140140a00e888da8256000b902a48000000000000000000000000000000000000000000000001bfe499450a021140140a00e888da80d6000b902a48000000000000000000000000000000000000000000000001bfe499450a021140140a00e888ca8256000b902a48000000000000000000000000000000000000000000000001bfe499450a021140140a00e888ca80d6000b902a48000000000000000000000000000000000000000000000001bfe499450a021140140a00e8889aa256000b902a4820b4954c6bc91380c240c2e445405b20d78ce572444098935b2499410a021140140a00e888da8256000b902a480623b881301687a60d62a25094ee20d22321eb0363062bd9cb6499410a021140140a00e888da80d6000b902a480c90b10f71cb01ac111114d2218b038c183551488e3794a7a77499410a021140140a00e888ca8256000b902a48"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8499450a021140140a00e888daa2d6000f902a48"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7499450a021140540a00e8a8daa2d6000f800c18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S104.C202
