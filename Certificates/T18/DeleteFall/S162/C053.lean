import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 333139 through 333147 of forest segment 162 (6 roots,
walk cost 704). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S162.C053
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "13fe7198102120148520a8a89549a009480951090280000000000000000000000000000000000000000000000023fe7198102120148520a8a89549a009400951090281cd43d61381848960919942395d1825a123d623206062a475547190102120148520a8a89549a009480951090280000000000000000000000000000000000000000000000023fe3198502120148520a8aa8549a009400951090280686814b7412c21ca28982f1a80b7a18d4c0c229e240bb04c843198102120148520a8aa9549a0094809510902810980cc5731eb3a8448840d1bd2b02906844ed611c5106045963198102120148520a8aa9549a009400951090281ac5b82228cca3a5f122200204ae8c1e8308e958d4c683e51873198102120148520a8aa8549a0094809510902822d3c0a4301835a14e125e18b824824e5119eb6b10302ac90ce3190502120148520a8aa9549a00940095109028"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77198502120148520a8aa9549a80d48005108438"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "87198502120148520a8aa9549a00d4808110952887198502120148520a8aa9549a8094800520a138"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "57198502120148520a8aa9549a00d48095109028"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "57198502120148520a8aa9549a0094809520a118"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "87198502120148520a8aa9549a00d68084109428"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S162.C053
