import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 210195 through 210202 of forest segment 102 (5 roots,
walk cost 1093). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S102.C015
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1ea10d8e4453022c0629c2d5222c034d04ac4419dcf0963703469d450a021140540200e8a80aa22091a4002f80000000000000000000000000000000000000000000000001bfe69d450a021140440a00e8a80aa22091a4002b88000000000000000000000000000000000000000000000001bfe49d450a021140540a00e8a80a832091a4002b880486c48a4ae03781c1394cc724e57814c5c06113511218404c149d450a021140540a00e8a80a83209184002b880000000000000000000000000000000000000000000000017fe49d450a021140540a00e8a80a832090a4002b88167215af540d10b0081246e4298069a2b1120973c233960887749d450a021140540200e8a80aa32091a4002f8016c4a8241962681de8689c049ca11c22e790c8531626832b95a49d450a021140540200e8a80aa32011a4002f80000000000000000000000000000000000000000000000001bfe49d450a021140440a00e8a80aa32091a4002b8816a189cc3c4d00bc092a08d520cd0323020969185ee397de99b49d450a021140440a00e8a80aa32011a4002b88000000000000000000000000000000000000000000000001bfe49d450a021140440a00e8a80a832090a5002b880e82862d3384f040891ad4c6990a600412422b7946971d9959549d440a021140540200e8a80aa32091a4002f80000000000000000000000000000000000000000000000001bfe499450a021140540a00e8a80a832091a4002b88000000000000000000000000000000000000000000000001bfe29d450a021140540a00e8a80aa32011a4002b880000000000000000000000000000000000000000000000023fe29d450a021140540200e8a80aa32011a5002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d450a021140540a00e8a80aa32091a5002b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d450a021140540a00e8a80aa32091a4002f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "869d450a021140540a00e8a80aa32091ad000b88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "869d450a020140540a00e8a80aa32091b5802a88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d450a020140540a00e8a80aa32091b5002b88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S102.C015
