import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 300751 through 300766 of forest segment 146 (4 roots,
walk cost 157). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S146.C055
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1504ace201481619af445c31408129dd178da65240c42f9a88c495430a022150540a00d34027801720a0500f80000000000000000000000000000000000000000000000001ffe495430a022150540a00d34027011320a0500fa00b048d66384826014f6c5c81408119da57816c8a5c851951c92495430a022150540a00d34027001720a0500fa00000000000000000000000000000000000000000000000023fe495430a022150140a00d140270256200fa20e000000000000000000000000000000000000000000000000023fe495430a022150140200d150270256200fa20e0022163d66424855380d14067889c623da752c0c42423814c79ad495430a022050140a00d150270256201f820e000000000000000000000000000000000000000000000000023fe495410a022150540a00d34027811320a0500ba00000000000000000000000000000000000000000000000023fe495410a022150540a00d34027801720a0500ba0"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨3,hex% "8495430a022150540a00d34027f10700a0403c586495430a022150540a00d34027811f20a0500fa07495430a022150540a00d150270256201fa20e10"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "6495430a022150540a00d34027f10f00a0403858"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def packets : List Packet := [data0,data1]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append (single data1 hit1))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S146.C055
