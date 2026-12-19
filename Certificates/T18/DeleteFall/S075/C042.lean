import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 153835 through 153841 of forest segment 75 (5 roots,
walk cost 984). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C042
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨12,hex% "17fe61d0702120140560a00d70105432a000b815440000000000000000000000000000000000000000000000001ffe61d0702120140560a00d30105432a810a8154400000000000000000000000000000000000000000000000013fe61d0702120140560a00d30105432a010b815440091138b063d0d1a80649c2b8314e42c061a4446c4ef0958266561d0702120140460a00d70105432a000b8154400000000000000000000000000000000000000000000000017fe61d0702020140560a00d70105432a010b8154400000000000000000000000000000000000000000000000013fe41d0702120140560a00d70145432a000b81544014f0b4705c4ce2a08249c0c532087017119849395a4786770a241d0702120140560a00d30145432a010b8154400000000000000000000000000000000000000000000000013fe41d0702020140560a00d70145432a010b8154400000000000000000000000000000000000000000000000013fe21d0702120140560a00d70145432a000b8154400000000000000000000000000000000000000000000000013fe21d0702120140560a00d30145432a010b8154400000000000000000000000000000000000000000000000017fe21d0702020140560a00d70145432a010b81544004b2343063d0e1a8063a4b10314872e06124640bcf16958266521d0702020140560a00d70145432a010a815440"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "861d4702020140540a00d70145432a817e000788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "761d4702020140540a00d70145432a817c000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "861d0702120140560a00d70145432a810b815540861d4702120140540a00d70145432a800b815d08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "861d0702121140560a00d70145432a810b815440"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 5 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S075.C042
