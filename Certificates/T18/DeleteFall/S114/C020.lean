import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 234950 through 234967 of forest segment 114 (8 roots,
walk cost 677). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S114.C020
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe69d410a020140540a00e2a80aa32011a8001788000000000000000000000000000000000000000000000001bfe69d410a020140440a00eaa80aa32091aa0017880000000000000000000000000000000000000000000000023fe699410a020140540a00e2a80aa32011a80017881446c44f726035818129cc87258b794f1500411c10d21ada87c695410a020140540a00eaa80aa32011aa00178804861943024313c1af71564418832bc2d540ee101914ad67990695410a020140540a00eaa80aa32011a8001788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d410a020140540a00eaa80aa32091b8001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d410a020140540a00eaa80aa32091be000788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d410a020140540a00eaa80aa32091ba001788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "869d430a021140540a00eaa80aa320912a010788869d430a021140540a00eaa80aa320902a012788"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "869d430a020140540a00eaa80aa320912a011788"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "869d4302020140540a00eaa80aa320912b815508869d4302020140540a00eaa80aa320902b817508"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S114.C020
