import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 281080 through 281555 of forest segment 137 (55 roots,
walk cost 3208). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S137.C000
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "17fe495c11a020150540a00d020c848de04a8400f800000000000000000000000000000000000000000000000017fe495411a022150540a00d020c848de04a8400f800000000000000000000000000000000000000000000000023fe495411a022150540a00d020c848dc04a840079016d7260c208aa3442f381033348f83228704674ac0a28b10439491c11a122150540a00d2a0884ad4011c0007880000000000000000000000000000000000000000000000023fe491c11a122150540a00d2a0884ad4001c0007880000000000000000000000000000000000000000000000023fe491c11a122150540a00d2a0884ad0011c0007880000000000000000000000000000000000000000000000023fe491c11a122150540a00d2a0884a54011c0007880000000000000000000000000000000000000000000000023fe491c112122150540a00d2a0884ad4011c0007880000000000000000000000000000000000000000000000023fe491c10a122150540a00d2a0c84ad4001c0007880a6835c40242a3bd115898323ccd70468514f08b0024af46d89491c10a122150540a00d2a0884ad4011c0007881c802d4f8a5a238cc40b0b058191489cd540e5090c81bd54186491c10a122150540a00d2a0484ad4011c0007880000000000000000000000000000000000000000000000023fe491811a122150540a00d2a0884ad4011c0007880000000000000000000000000000000000000000000000023fe491411a122150540a00d2a0c84ad4001c0007880000000000000000000000000000000000000000000000023fe490c312122150540a00d2a0884ad0015c000f801e661150704091b4a8389710322b33c2d410702b8e2524f1db1490c11a122150540a00d2a0884ad4011c0007880000000000000000000000000000000000000000000000023fe415c11a023150140a00d0288848d284a8402b80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨6,hex% "8495411a022150540a00d2a8c8492811b4002f888495411a023150540a00d2a8c8492811a4002f887495411a023150540a00d2a8c8492811a5002b888491411a023150540a00d2a8c84928158500ab888491411a023150540a00d2a8c8492815a5002b888491411a023150540a00d2a8c8492815a4002f88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7491c312122150540a00d2a8c84ad0015c000f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨4,hex% "8491c112122150540a00d2a8c84ad4015c000f888491c112122150540a00d2a8c84ad4015a0017888491c31a122150540a00d2a8c84ad0011d000b887491c31a122150540a00d2a8c84ad0011c000f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8491c11a122150540a00d228c84ad4011f80a840"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "5491c11a122150540a00d2a8c84ad4011c000f88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨8,hex% "8491c11a023150540a00d2a0c84ad2800a602b908491c11a023150540a00d2a0c84ad2000a602f908491c11a023150540a00d228c84ad600a8400f908491c11a023150540a00d028c84ad4010f94a8408491c11a023150540a00d228c84ad4010f90a8408491c11a123150540a00d228c84ad4010f80a8407491c11a023150540a00d2a8c84ad4000f810c188491c11a122150540a00d2a8c84ad4011d000b88"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "7495c11a023150540a00d2a8c84854018c100f888491c11a023150540a00d2a0c84ac2800a60ab90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨6,hex% "8495c11a022150540a00d2a8c848548195100b908495c11a022150540a00d028c84855c19514a8408495c11a022150540a00d2a0c84855c195100a608495c112122150540a00d2a8c848d4015a0017888495c112122150540a00d2a8c848d4000f815c088495c11a122150540a00d2a8c848d4000f811c08"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "8495c11a022150540a00d2a8c848520194102f90"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "8495c11a022150540a00d2a8c848568194100b90"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "7495c11a022150540a00d2a8c848560194100f90"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨5,hex% "8495c11a023150540a00d2a0c848d6000a600f908495c11a023150540a00d2a0c848d2000a602f907495c11a023150540a00d2a0c848d2800a602b908495c11a022150540a00d2a8c848d60114100f908495c11a022150540a00d2a8c848d20114102f90"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "7495c11a023150540a00d028c848d284a8402b90"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "8495c11a023150540a00d028c848d204a8402f90"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "7495c11a023150540a00d028c848d604a8400f90"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨2,hex% "7495c11a023150540a00d2a8c848d2002d100b888495c11a023150540a00d2a8c848d2000f902818"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨2,hex% "7495c11a023150540a00d2a8c848d6000b800d188495c11a023150540a00d2a8c848d2002c100f88"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨3,hex% "8495c11a022150540a00d2a0c848da800a602b908495c11a022150540a00d2a8c8489a01a0102f908495c11a022150540a00d2a8c8489e01a0100f90"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨2,hex% "8495c11a022150540a00d2a0c848de000a600f908495c11a022150540a00d2a0c848da000a602f90"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def data19 : Packet := ⟨1,hex% "7495c11a022150540a00d028c848da84a8402b90"⟩
theorem hit19 : Packet.valid table data19 = true := by decide +kernel

def data20 : Packet := ⟨1,hex% "7495c11a022150540a00d028c848da04a8402f90"⟩
theorem hit20 : Packet.valid table data20 = true := by decide +kernel

def data21 : Packet := ⟨1,hex% "7495c11a022150540a00d028c848de04a8400f90"⟩
theorem hit21 : Packet.valid table data21 = true := by decide +kernel

def data22 : Packet := ⟨3,hex% "8495c11a022150540a00d2a8c848d8002f8034187495c11a022150540a00d2a8c848d8002b8035187495c11a022150540a00d2a8c848da002b802518"⟩
theorem hit22 : Packet.valid table data22 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20,data21,data22]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append ((single data18 hit18).append ((single data19 hit19).append ((single data20 hit20).append ((single data21 hit21).append (single data22 hit22)))))))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 55 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S137.C000
