import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 107815 through 107822 of forest segment 52 (3 roots,
walk cost 370). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S052.C070
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "121535c778a00891651b0c83a56d708af881812186a8225ac627118302120108500a40a955c0126a04aa81a5000ef4280b0c0511b48e6152642a0430d8e0be20114e95b7064427118302120108500a40a955c0106a04aa81a510000000000000000000000000000000000000000000000001bfe7118102120108520a40a955d0123a812900aaa0000000000000000000000000000000000000000000000001bfe7118102120108520a40a955d0107a812900aaa0000000000000000000000000000000000000000000000001bfe7118102120108520a40a955d0107a812900aa800a7691e0405c68b20b12543395a97988112e088b8035310582e7118102120108520a408955d0123a812900aaa022a59c0d1386f240ac484c88990a611f0181c129d2b134d40f07118102120108520a408955d0107a812900aa8008b1160e5352c40ce08982f1b40c5220b49ca2744cf09388c197118102120108420a40a955d0107a812900aaa00000000000000000000000000000000000000000000000023fe7118102120108420a40a955d0107a812900aa800613c16931180689c82c5ea138253a5a0611eb1aa26822b30cf6118102120108520a40a955d0107a812900aa80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "77118102120108520a40a955d0127a812910aaa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "77118302120108520a40a955c0126a04aaa1a510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "87118302120108520a40a955c012fa8480a0aa88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S052.C070
