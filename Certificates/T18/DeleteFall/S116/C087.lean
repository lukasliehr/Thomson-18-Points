import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238643 through 238644 of forest segment 116 (2 roots,
walk cost 192). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C087
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨14,hex% "1ffe699010a021140540a00eaa84a82c2855000ab800072058f53a2d40ccb8152248d8a4348b09e0513cc074429c8f689010a021140540200eaa8caa2c2855000ab80068225822820d3b8d17ac2a2246643440740e55be2c0a9815a1689010a021140540200eaa88aa2d28550002b801682244f2b62c38cc08282e48d8052222740e55bccd0928a1c3689010a021140540200eaa88aa2c2855000ab80023280f053c48699c9611710314538c2b221a678a098b87c88d689010a021140440a00eaa8caa2c2855000ab800000000000000000000000000000000000000000000000023fe619010a021140540200eaa88aa2d28550002b801872046b5362f438c58092048d065458b09e0523da270207c8e499010a021140540200eaa8caa2d28550002b801e62900e1b6303890a4ac2c4a22c50044194f07b9660b78e9a4499010a021140540200eaa8caa2928550002b800000000000000000000000000000000000000000000000023fe499010a021140540200eaa8caa2528550002b800000000000000000000000000000000000000000000000023fe499010a021140540200ea28caa2d28550002b800000000000000000000000000000000000000000000000023fe499010a021140540200e8a8caa2d28550002b801672044e6b20040cc57c52a1246c5aa2009e0523ccd720c09bc499010a021140540200e2a8caa2d28550002b800000000000000000000000000000000000000000000000023fe499010a021140540200caa8caa2d28550002b80046291401b20f3b90d4c42b125062280d194f07b9710b204dad499010a021140500200eaa8caa2d28550002b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "5699010a021140540a00eaa8caa2d28550002b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8699010a021140540a00eaa8caa2c2855000ab90"⟩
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
end Thomson18.Deletion.Images.Fall.S116.C087
