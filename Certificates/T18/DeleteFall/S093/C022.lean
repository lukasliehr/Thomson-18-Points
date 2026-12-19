import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 192098 through 192322 of forest segment 93 (19 roots,
walk cost 758). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S093.C022
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨0,hex% "0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "84954302122148540a40e8284a8324315584a81084954302022140540a00e8284a8374316a805588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8491c10a023140560a40e8284a8270026855aa80"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "8491c10a223140540a00e8284a8374058500ab887491c10a223140560a00e8284a8374058180aa8884918102223140560a40e8284a837405aa8554008495c30a023140540a00e8284a82700268512f808495c10a023140560a00e8284a8270026851ab808495c10a023140560a40e8284a8270026851aa80"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨5,hex% "8495c30a222140540a00e8284a8374002f8134087495c30a222140540a00e8284a8374002b8135087495c10a223140540a00e8284a837401a5002b887495c10a223140540a00e8284a837400aa8185888491c10a223140540a00e8284a8374058580aa88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "54918102022140560a40e8284a837425aa85550084918302122148540a40e8284a837425a0055580"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "8491c10a023140560a00e8284a832425ab84a8108491c10a023140560a40e8284a832025aa84a8507491c10a023140560a40e8284a832425aa84a810"⟩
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
end Thomson18.Deletion.Images.Fall.S093.C022
