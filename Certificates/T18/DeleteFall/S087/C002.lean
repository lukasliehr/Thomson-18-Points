import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 179072 through 180170 of forest segment 87 (53 roots,
walk cost 4144). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S087.C002
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨6,hex% "23fe6954312020140540a40e02842a354212a005580000000000000000000000000000000000000000000000001bfe4954312020140540a40e82842a374012a8055800000000000000000000000000000000000000000000000023fe4954312020140540a40e82842a374012a0055800c05222f3b82d1146c225706818a4102f1397130ca74c3c405b4954312020140540a00e82842a3702174000f88000000000000000000000000000000000000000000000001ffe4954312020140540a00e82842a3702164000f880000000000000000000000000000000000000000000000023fe4954312000140540a00e82842a374017c000f80"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "8495c11a021140540a00e82842a37421a5002b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7495c11a021140540a00e82842a37421a4002f88"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7495c11a020140540a00e82842a37421bc000f887495c11a020140540a00e82842a37421b4002f88"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7495c31a021140540a00e82842a374202a812588"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "7495c312020140540a00e82842a374212a8155888495c31a020140540a00e82842a374202a813588"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7495c312020140540a40e82842a374212a815580"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "6495c312020140540a00e82842a374202f817408"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "8495c31a021140540a00e82842a324212f84a810"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "7495c31a021140540a00e82842a320212f84a850"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "7495c31a020140540a00e82842a374213c000f88"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨4,hex% "7495c31a120140540a00e82842a320211f84a8506495c312020140540a00e82842a374217c000f888495c312020140540a00e82842a3742178001f888495c312020140540a00e82842a374216a805588"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨7,hex% "8695c11a020140540a00e82842a35421b4002f888695c11a021140540a00e82842a35421a4002f888695c11a021140540a00e82842a35421a5002b888695c11a021140540a00e82842a35421a5802a888695c11a021140560a00e82842a35421a1802a888495c312120148540a40e82842a324215584a8108495c312120140540a00e82842a374214a805588"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨4,hex% "7695c312020140540a00e82842a354212a8155888695c31a020140540a00e82842a354202a8135888695c31a021140540a00e82842a354202a8125888695c11a020140540a00e82842a35421bc000f88"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "6695c312020140540a40e82842a354212a815580"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "7695c312020140540a00e82842a354202f817408"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨1,hex% "7695c31a020140540a00e82842a354213c000f88"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "7695c312020140540a00e82842a354216a805588"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨1,hex% "8695c312020140540a00e82842a3542178001f88"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨1,hex% "7695c312020140540a00e82842a354217c000f88"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def data19 : Packet := ⟨1,hex% "7695c312120140540a00e82842a354214a805588"⟩
theorem hit19 : Packet.valid table data19 = true := by decide +kernel

def data20 : Packet := ⟨3,hex% "8495450a221140560a00e8280aa32096a011ab808495450a221140560a40e8280aa32096a011aa808491450a221140560a40e8280aa32096a015aa80"⟩
theorem hit20 : Packet.valid table data20 = true := by decide +kernel

def data21 : Packet := ⟨9,hex% "8691410a021140560a40e8280aa32096a845aa808495430a220140540a00e8280aa32096a8113f808495430a221140540a00e8280aa32096a8112f808495410a221140540a00e8280aa32096a811af808495410a221140560a40e8280aa32096a811aa808491410a221140560a40e8280aa32096a815aa808495470a320140540a00e8280aa32096a0111f808495470a221140540a00e8280aa32096a0112f808495450a221140540a00e8280aa32096a011af80"⟩
theorem hit21 : Packet.valid table data21 = true := by decide +kernel

def data22 : Packet := ⟨3,hex% "8695410a021140540a00e8280aa32096a841af808695410a021140560a00e8280aa32096a841ab808695410a021140560a40e8280aa32096a841aa80"⟩
theorem hit22 : Packet.valid table data22 = true := by decide +kernel

def data23 : Packet := ⟨1,hex% "8695430a021140540a00e8280aa32096a8412f80"⟩
theorem hit23 : Packet.valid table data23 = true := by decide +kernel

def data24 : Packet := ⟨2,hex% "7695430a120140540a00e8280aa32096a8411f808695430a020140540a00e8280aa32096a8413f80"⟩
theorem hit24 : Packet.valid table data24 = true := by decide +kernel

def data25 : Packet := ⟨1,hex% "8699410a021140560a40e8280aa32092a845aa80"⟩
theorem hit25 : Packet.valid table data25 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20,data21,data22,data23,data24,data25]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append ((single data18 hit18).append ((single data19 hit19).append ((single data20 hit20).append ((single data21 hit21).append ((single data22 hit22).append ((single data23 hit23).append ((single data24 hit24).append (single data25 hit25))))))))))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 53 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S087.C002
