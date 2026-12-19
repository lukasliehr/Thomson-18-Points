import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 245914 through 245915 of forest segment 120 (2 roots,
walk cost 114). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S120.C025
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "226629e74a0900044b1b8ad8a1a203c8e5a9900a46531df25ae499410a023140540200e8a89a8252802b80211820209d8f28d20329045b62e0c58013466495c7591507a078dbe499410a023140540200e8a89a80d2802b802118226734900a0a71240c1a96f8b00f71022329104b467596cd9b0499410a023140540200e2a8ca8252802b80211822e5244c5b48f3c0c540c20899105316f70ce52244d0801bda6499400a023140540200eaa89a8252802b80211822e2192a1acaf6c0e1609008991038d4c684ae4bd622024ada4499400a023140540200eaa89a80d2802b80211822e4940a5b48f3c0c240c2c899105016c78ce5724440b7bb99d499400a023140540200e2a8da8252802b80211822e0a0c22808f6c14961d638991038c252384d5a40c7a960dbf499400a023140540200e2a8da80d2802b802118"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "5499410a023140540a00eaa8da82d2802b8021188499410a003140540a00ea28da82d2802b90a848"⟩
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
end Thomson18.Deletion.Images.Fall.S120.C025
