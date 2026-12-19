import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 300821 through 300902 of forest segment 146 (6 roots,
walk cost 298). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S146.C066
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨9,hex% "23fe495430a022150540a00d3a021f10600141050580000000000000000000000000000000000000000000000023fe495430a022050540a00d3a007010f2007a014280000000000000000000000000000000000000000000000023fe495430a022050540a00d3a007002f2007a01428202091c74262550daf62c064c48d28c4752d80438d0785a2893495430a022050540a00d38006f10f00784018181046280f72da748ca2344301018b4bd4e3c5032c0c40b73084e4954302022150540a00d38023710f00784018180000000000000000000000000000000000000000000000013fe4954302022150540a00d38023710e007840181816912a08618818940e19ded3b42402e2e8304a3246f417b148e4954302022150540200d3500f80b012ae000f8006d3260058885884ee429ec3b4248016270caf4262a333d1dbb4954302022150540200d3500f80b012ac000f80147704ab62089799a304450100ef2ad9142a066a48170dd508b4954302020150540a00d3500f80b012ae000f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8495430a022150540a00d3a027812f2007a00a286495430a022150540a00d3a027f10700141058587495430a022150540a00d38027f10f0078401818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495430a022150540a00d3a027012f200fa01428"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "84954202022150540a00d1502f00d4068e501fa064954302022150540a00d3500f80b012ae400fa0"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S146.C066
