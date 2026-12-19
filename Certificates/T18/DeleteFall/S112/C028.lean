import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229491 through 229506 of forest segment 112 (10 roots,
walk cost 469). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C028
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "4d88d6e4bd103b0253100a7a14c819a05a4e3209d1284cd43569d410a021140500a00caa9c0a01501239454200000000000000000000000000000000000000000000000023fe69d410a021140500a00caa9c0801501239454200000000000000000000000000000000000000000000000023fe69d410a021140500a00caa980a015012394542018b8810a1406f238a7684c97a9061c60c0348129d2b13b12c3969d4102020140500a00eaa8caa01501239155000000000000000000000000000000000000000000000000023fe68d410a021140500a00caa9c0a0150123945420"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨5,hex% "869d430a021140520a00eaa9c820150123905520769d430a021140520a00eaa9c0a0150123945420869d4302020140520a00eaa9caa0150123915500769d4302020140500a00eaa9caa0150123915508869d430a020140500a00eaa9caa0150123911508"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302020140500a00eaa9caa0150027917408"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "769d430a021140500a00eaa9c020150127945520669d430a021140500a00eaa9c0a0150127945420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "769d430a021140500a00eaa9caa0150124100798669d430a021140500a00eaa9c820150127905520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 10 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C028
