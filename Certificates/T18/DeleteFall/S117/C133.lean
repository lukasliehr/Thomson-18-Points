import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 240938 through 240953 of forest segment 117 (5 roots,
walk cost 601). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C133
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "17fe499410a020140540a00eaa8da82da0007802e080c173082381657aa098a1a3194ef0b926209714340c82b48c27499410a020140540a00eaa8da82da0003802e08000000000000000000000000000000000000000000000001bfe499410a020140540a00eaa8da22d8002e1007880ce28a2f3b42c02c692215068190520c12097178cae49fae503499410a020140540a00ea28da82da0003802e080ce28a2f3b42c02c692215068190520c12097178cae49f86d86499410a020140540a00e2a8da82da0003802e081f0114f15b52e520811980c6422850167499a27146f205b9152499410a020140540a00caa8da82da0003802e080e62052f52d110404c1b4ae419801114b6a6300bc6571eab88a499410a020040540a00eaa8da82da0007802e081f0288915312d438e030c2b642264280b49ca37b44e09344d21499400a020140540a00eaa8da82da0003802e080000000000000000000000000000000000000000000000023fe499400a020040540a00eaa8da82da0007802e080ed02931638c8285622406f6080a82cae6a22938c2433ea5028491410a020140540a00eaa8da82da0007802e080ed02931638c8285622406f6080a82cae6a22938c2433cc0173491410a020140540a00eaa8da82da0003802e08040090ad58d5043cee3452c120c46016909ca36b9517c2a99a4491410a020040540a00eaa8da82da0007802e080000000000000000000000000000000000000000000000023fe489410a020140540a00eaa8da82da0003802e08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7499410a020140540a00eaa8daa2d8003e100788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "8499410a020140540a00eaa8daa2de0007800e18"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "6499410a020140540a00eaa8daa2da0007802e18"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8499410a020140540a00eaa8daa2ca000790aa188499410a020140540a00eaa8daa2ca000780ae18"⟩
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
end Thomson18.Deletion.Images.Fall.S117.C133
