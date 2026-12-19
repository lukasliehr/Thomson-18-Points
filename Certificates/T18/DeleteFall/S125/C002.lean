import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 256632 through 256875 of forest segment 125 (49 roots,
walk cost 3570). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S125.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "20f094f15b54e224081984c6460850169311a271c617967b87e695430a021140540200f2a84aa320102e000788000000000000000000000000000000000000000000000001bfe695410a021140540200eaa84aa32010ae000788000000000000000000000000000000000000000000000001bfe695410a021140500a00eaa84aa32010ae0007880000000000000000000000000000000000000000000000023fe6944302120140540a00f2a80a83209007805c080000000000000000000000000000000000000000000000023fe6944302120140540200f2a80aa3209007805c081246c4507a143581812b8c773162794e98a8011c10d21809447615410a021140540a00f2a84aa32011aa0007880ab409ed330310406a21d2e419a062a040bc4b88cae49e9c94e615410a021140540a00f2a84a832011aa000788"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7695430a020140540a00faa80aa3209138001f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7695430a020140540a00faa80aa320913e000788"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "86954302020140540a00faa80aa320917a0017887695430a020140540a00faa80aa320913a001788"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "76954302020140540a00faa80aa3209178001f88"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "76954302020140540a00faa80aa320917c000f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7695430a120140540a00faa80aa320900f811c08"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "16954302120140540a00faa80aa320900f815c08"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7695430a120140540a00fa080aa320911f80aa40"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "8695430a120140540a00faa80aa320911e000788"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "76954302120140540a00faa80aa320915a001788"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨12,hex% "8691410a021140540a00faa84aa32015a5002b888691410a021140540a00faa84aa32015a4002f888691410a021140540a00faa84aa32015ac000f887691410a021140560a40faa84aa320158280aa088691410a021140560a40fa084aa32015aa80aa408691410a021140540a00faa84aa32015aa0107888691410a021140540a00faa84aa32015a8010f888691410a121140540a00faa84aa32015a8010f808691410a120140540a00faa84aa32015a8011f808691410a120148540a00faa84aa32015a801178086954302120148540a00f8280aa320915784a84086954302120140540a00faa80aa320915e000788"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨4,hex% "76954102120148540a00faa84aa32011a80157808695410a120140540a00faa84aa32011a8011f807695410a021140540a00faa84aa32011a8010f888695410a021140560a00faa84aa32010a8018b88"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨2,hex% "7695410a021140540a00faa84aa32010aa0187888695410a021140560a00faa84aa32010aa018388"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "7695410a021140540a00faa84aa32011aa010788"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨6,hex% "8695410a021140540a00f8284aa32011af84a8408695410a021140560a00fa084aa32011ab80aa4086954102021140560a00faa84aa32011ab8154008695410a020140540a00faa84aa32010ab8195088695410a020148540a00faa84aa32011aa0117807695410a020140540a00faa84aa32011aa011788"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨1,hex% "7695410a021140540a00faa84aa32011ae000788"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨6,hex% "8695430a021140540a00f8284aa320112f84a84076954302020140540a00faa84aa320102f8174088695430a021140560a00fa084aa320112b80aa408695430a021140560a00f8284aa320112b84a8408695430a020140540a00faa84aa320102b8135088695410a020140540a00faa84aa32011b5002b88"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨1,hex% "7695430a021140540a00fa084aa320112f80aa40"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨1,hex% "8695430a021140540a00faa84aa320112d000b88"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def data19 : Packet := ⟨1,hex% "7695430a021140540a00faa84aa320112c000f88"⟩
theorem hit19 : Packet.valid table data19 = true := by decide +kernel

def data20 : Packet := ⟨3,hex% "8695430a020140540a00faa84aa320113d000b888695430a020140540a00f8284aa320113f84a8407695430a021140540a00faa84aa320112e000788"⟩
theorem hit20 : Packet.valid table data20 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append ((single data18 hit18).append ((single data19 hit19).append (single data20 hit20)))))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 49 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S125.C002
