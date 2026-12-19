import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 385155 through 385240 of forest segment 188 (16 roots,
walk cost 588). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S188.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "12a74502804cc3b4a3011eb72c2f320108b4e92888c50d8c1ae4158310128150500d702850450270114a80570014d4ac6e8900c11c26415f05802c821d178cc4129a72a67bdbd4158310128150100d702850454270114a8057000000000000000000000000000000000000000000000000023fe4158310128110500d702850450270114a8057000000000000000000000000000000000000000000000000023fe4158310128110500d602850454270114a80570014913a23304ef2140c5c1a86890e090718012b31d8f517deda64154318028150500d702850454260003f00703014913a23304ef2140c5c1a86890e090718012b31d8f517df5a64154218028150500d702850454270003f00703006222de68aa006a4e12b10e5a5a0389ca304ac1be3022135c8a4154118028150500d70285045427811a8001f080000000000000000000000000000000000000000000000017fe4154112028150500d70285045427811a8011f000000000000000000000000000000000000000000000000023fe0158310128150500d702850450270114a8057000000000000000000000000000000000000000000000000023fe0158310128150100d702850454270114a805700"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "44158312128150500d702850454370114a805708"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "8415411a128150500d70285045437811a8011f0084150112128158520d30285045437811a801d58084154312128150500d7028504542781210315f00"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7415411a028150500d70285045437811a8011f08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨7,hex% "8415431a028150500d702850454268013f02b0307415411a028150500d70285045437811b8001f088415411a029150520d70285044037811ab022a208415411a029150500d70285045437811ab01050874150112029150520d30285045437811ab01d4807415411a028150500d70285045437811aa01170884150112029158520d30285045437811aa01d480"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨4,hex% "84154312028150500d702850454378117a00170874154312028150500d702850454378116a0057088415431a028150500d7028504543781138001f086415431a028150500d702850454270013f027030"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 16 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S188.C012
