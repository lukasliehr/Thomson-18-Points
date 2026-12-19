import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 239407 through 239457 of forest segment 116 (14 roots,
walk cost 928). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C222
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "23fe69d4302020140540a00eaa8c88085c0541054200000000000000000000000000000000000000000000000013fe69d0302020140540200eaa888a095c155005420000000000000000000000000000000000000000000000001ffe6994302021140560a00eaa88a8015c1540604201ac40d3121d660044f538b0600828c1236bd480adc531d4d0916994302021140560200eaa88a8015c15406052022b40d3021d866840e5144f8b0043a6036bd4812dc13148adac6994302021140560200eaa88a8015c1540205200000000000000000000000000000000000000000000000017fe6994302021140560200eaa80a8015c15406052016d40d3021c0610591538af23002816236bd480adc73278b9b66994302021140460200eaa88a8015c1540605201ab11d9028d20329110b88f230028b606495c75854f1a10fdb66990302021140560200eaa88a8015c1540605200286246d50171340ef215c24188163d2b740a710da08a83fda26984302021140560200eaa88a8015c1540605200000000000000000000000000000000000000000000000023fe49d4302020140540a00eaa8c88085c154105420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d4202020140540a00ea28caa015c17511a840869d4302020140540a00eaa8caa015c075116008"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669d4302020140540a00eaa8c8a015c175105420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "869d4202020140540a00ea28caa095c15511a840769d4302020140540a00eaa8caa015c160105518869d4302020140540a00eaa8caa0148175100b90769d4302020140540a00ea08caa015c17510aa40"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "569d4302020140540a00eaa8c8a095c155105420"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "169d4302021140560a00ea08caa095c15400aa40869d4302020140560a00eaa8c8a095c155005420769d4302020140540a00ea08caa095c15510aa40"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "869d4302020140540a00eaa8caa017c024117408869d430a021140560a00ea088a8095c0aa460520869d4302021140560a00eaa88a8095c154060520"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C222
