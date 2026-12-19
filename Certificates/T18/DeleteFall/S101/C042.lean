import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 207122 through 207130 of forest segment 101 (5 roots,
walk cost 661). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S101.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "17fe699450a020140500a00e8a98aa2ca000780ae0816c8a006395a470dea8092178ca74c2240b96c520c203553452689450a020140500a00e8a98aa2ca000780ae080257306a590c068a078a1e91942f3b96c00889829a68a1a8557689450a020140500a00e8a98aa2ca000380ae080c728a2f4382d0306b241496898a4188102e1178cae49daf552689450a020140500a00c8a98aa2ca000780ae0814b0904e6819043cf131523220cc5a61109ca31380d7a8c19a5689450a020040500a00e8a98aa2ca000780ae08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "7699450a020140500a00e8a9caa2da0007802e188699450a020140500a00e8a9caa2de0007800e187699450a020140500a00e8a9caa2d8003e100788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6699450a020140500a00e8a9caa2ca000780ae18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7699450a020140500a00e8a9caa2da000f802c18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S101.C042
