import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 268772 through 268833 of forest segment 131 (19 roots,
walk cost 841). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S131.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨2,hex% "e25b6230202c3412f515c469881721e32aa27101904adc6c67495c11a022150540a00c2a09848dc0007801c180000000000000000000000000000000000000000000000023fe495c11a022150540a00c2a09848d4000b801518"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8495c11a022150540a00c2a8d848de000f800c187495c11a022150540a00c2a8d848dc000b801d187495c11a022150540a00c2a8d848de000b800d18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c11a022150540a00c2a8d848dc000f801c18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨7,hex% "8495c31a022150540a00c2a8d84805c1351028187491c21a022150540a00c2a8d84815c13515a0408495c312022150540a00c2a8d84815c1351150088495c312022150540a00c2a8d84815c0351170087495c31a023150540a00c2a8d84805c1251028187495c31a022150540a00c2a8d84815c1251114088495c31a022150540a00c2a8d84815c025113408"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨6,hex% "8491c21a022150540a00c2a8d84817c13415a0407495c312022150540a00c2a8d84817c1341150088495c312022150540a00c2a8d84817c0341170088495c312022150540a00c2a8d848948155100b908495c212022150540a00c228d84815c17511a8407495c31a022150540a00c2a8d848148135100b90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8495c21a022150540a00c228d84817c13411a840"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "8495c31a022150540a00c2a8d84807c134102818"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 19 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S131.C007
