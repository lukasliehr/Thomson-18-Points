import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229518 through 229541 of forest segment 112 (9 roots,
walk cost 1593). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C030
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "87ada129c8e1c0514b146219e8689c11c1405a4e564715c5f69d4302020140500a00caa98aa01501629055800000000000000000000000000000000000000000000000023fe69d4302020140500a00caa98aa0150062905580069706081341123cab530c7434cf508838300129e2b7274b0b769d0302020140500a00caa98aa01501629055801860a8655822281da8725e449c232c56e110d0601a87a88a0dc69d0302020140500a00caa94aa01501629055800000000000000000000000000000000000000000000000023fe699430a020140500a00caa9ca20950007811418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "869d430a020140500a00eaa9caa0150136100788769d430a020140500a00eaa9caa0150130101798"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302020140500a00eaa9caa0150162905588"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302020140500a00eaa9caa0150170101798"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4302020140500a00eaa9caa0150174100798"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "669d430a020140500a00eaa9caa0950007911418"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "769d430a021140500a00eaa9c020950107945520769d430a021140500a00eaa9c0a0950107945420"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "669d430a021140500a00eaa9c820950107905520"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 9 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C030
