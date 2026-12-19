import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 240794 through 240936 of forest segment 117 (14 roots,
walk cost 463). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S117.C131
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "cd28a0e3c42c02c692214f5340c820c12097178cae49eb9038499410a021140540a00eaa8da8282000b80ac181ea12d2821810704656c58712227185d06b00a22caf327be9ae499410a021140540200eaa89aa28200a5102b80000000000000000000000000000000000000000000000001bfe489410a021140540a00eaa8da82c2000b80ac180000000000000000000000000000000000000000000000017fe489410a021140540a00eaa8da82c0000b80ac181ea12d2821810704656c58712227185d06b00a22caf327bf9ae489410a021140540200eaa89aa2c200a5102b80000000000000000000000000000000000000000000000001ffe489410a021140540200eaa89aa2c2000f80ac180000000000000000000000000000000000000000000000013fe489410a020140540a00eaa88a82c8c68520aa80000000000000000000000000000000000000000000000001ffe489410a020140540a00eaa88a82c8868520aa901a1218112b12b3b90a809e360c268a904494ee5bc02836b4db3489410a020140540a00aaa88a82c8c68520aa8000000000000000000000000000000000000000010aa8207c3ff489410a020140540200eaa88a82ca868520ab80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "8499410a021140540a00eaa8daa2c2008590aa888499410a021140540a00eaa8daa2c2000f80ac18"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨6,hex% "7499410a020140540a00eaa88a82da8685202b908499410a020140540a00eaa88a82ca068520af908499410a020140540a00eaa88a82dd06852017908499410a020140540a00eaa8da82dc0205201f908499410a020140540a00ea88daa2da002a402f906499410a021140540a00eaa8daa2c200a5102b88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "7499410a020140540a00eaa8daa2dc001c100f887499410a020140540a00eaa8daa2d80017803a188499410a020140540a00eaa88a82cac68520aa908499410a020140540a00eaa88a82ca868520ab90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "8499410a020140540a00eaa8daa2d8003d100b887499410a020140540a00eaa8daa2d80034102f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 14 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S117.C131
