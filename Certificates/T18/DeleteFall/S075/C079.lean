import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 154127 through 154139 of forest segment 75 (8 roots,
walk cost 549). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S075.C079
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "18642811741ab394440a46f6280b4c50e13cf0310251b457c8341d4602020140540a00d70145426a817800178818570cf14ae04680c8089ea6242f3c540591a5821c2198c745c41d4602020140540a00d70145426a8178000f880000000000000000000000000000000000000000000000017fe41d4602020140540a00d70145426a8174000f8804771603481016998f5aa240b48f394625a606701914285a96e41d4602020140540a00d70145426a8170000f880a960e2130164521ed71e02684a323d278184b8a1c062b600b241d4602020140540a00d70145426a81380017881c82b010545ed49c611188b531314380b3c0c2784a3234a5ccd41d4602020140540a00d7014542688174000f880cc41201114eb6a9c988de01b4253c10623d315384b603eb43841d4302020140540a00d70145436a0174000f880000000000000000000000000000000000000000000000013fe41d4302020140540a00d70145436a007c000f880000000000000000000000000000000000000000000000023fe41d4302020140540a00d70145436a0074000f881872bc116c12b418611288e629c05c50249e06784a32373890f4154702020140540a00d70141436a0174000f8808959a2018505629af71e026848329de68244e44560532561164154502020140540a00d70145436a0174000f88"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "741d4702020140540a00d70145436a817a001788841d4702020140540a00d70145436a817a801588841d4702020140540a00d70145436a816a805588"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "741d4702020140540a00d70145436a8178001f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "641d4702020140540a00d70145436a817c000f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨3,hex% "841d0702121140560a00d70145436a810b815440841d4702120140540a00d70145436a800b815d08841d470a120140540a00d70145436a800b811d08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S075.C079
