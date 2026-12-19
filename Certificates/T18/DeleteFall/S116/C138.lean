import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 238860 through 238860 of forest segment 116 (1 roots,
walk cost 177). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S116.C138
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "17fe689410a020140540a00eaa8ca82ca008780aa080000000000000000000000000000000000000000000000017fe689410a020140540a00eaa8ca82ca0087802a0806954428609a07120579967714674ac2f8300221a2a6a32604d689410a020140540a00eaa88aa2ca008780aa080f0588312a466021a46394f6400228de151a285912e69fa5dbb689410a020140540a00eaa88aa2ca008780aa001c71160c3343103c881a92b434d1530020920b7146f49c2fd2b689410a020140540a00eaa88aa2ca0087802a0812a030f15bc501a1a1218ae621402b970899a208ce923f22d03689410a020140540a00caa88aa2ca008780aa081cd28d4c3c51023c090984b520d18300d2256279dc11959a0d2689410a020140540200eaa88aa2ca008780aa0806863829511a0889e78196538cae4bc2b6408202a266a1c80d2689410a020140440a00eaa88aa2ca008780aa0806954428609a07120579967714674ac2f8300221a2a6a3b7597689410a020100540a00eaa88aa2ca008780aa0810a58d311040661de4695d0600a119df06c4c8111cb52411dc1499410a020140540a00eaa8ca828a008790aa0010450d307b96701841695910316a1852f6c506141c521f705be289410a020140540a00eaa8ca82ca008780aa08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "6699410a020140540a00eaa8caa2ca008790aa08"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def packets : List Packet := [data0]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  (single data0 hit0)

def current := packets.flatMap Packet.keys
theorem size : current.length = 1 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S116.C138
