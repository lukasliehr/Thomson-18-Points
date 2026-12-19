import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 385140 through 385143 of forest segment 188 (2 roots,
walk cost 123). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S188.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "49334885a8710382f814ec40c867016a8302f1353129c624874158312028150500d70285045427011288057080000000000000000000000000000000000000000000000017fe4158312028150500d7028504542701128804f0802a58cee894c24018f811a958c8c095f001da9509c88992748c4158310028150500d7028504542701168805f00000000000000000000000000000000000000000000000001bfe4158310028150500d7028504542701148805f0002d3bc6a8b0500250b710c55a1c38288c315e1009a989f4d1a54158310028150500d702850454270112880570802a3c46d83c4902d0c311c572d41610d0415e3009a989dc919f4158310028150500d7028504142701168805f0002a3a46d83c5102d0c311c542d41610d0715e3009a989dc8d9f4158310008150500d7028504542701168805f00"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8415c31a128150500d702850454370101f01180884158312028150500d7028504543701168805f08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 2 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S188.C007
