import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 37301 through 38772 of forest segment 18 (50 roots,
walk cost 2992). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S018.C012
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨26,hex% "23fe6998102020118500a40a4074aa05504aa0155401c25a50d329ec80223090a729d31621ea7340b0889019993e75699410a020118500ac020074aa05504aa0015c00000000000000000000000000000000000000000000000013fe695c302120108500a80a0074aa3550005c056081a658c25130f14412f71140418838a9e129d30609cb6832a827695c302120108500a80a0074aa2554005c056080000000000000000000000000000000000000000000000023fe695c302120108500a80a0074aa2544005c056080000000000000000000000000000000000000000000000023fe695c302120108500a80a0070aa2554005c0560820a5a22c709e34902501ccd6c52b031f03b8412190a28c7301f695c302120108500a8020074aa25540528015c80000000000000000000000000000000000000000000000023fe6954302120108500a80a0074aa2554005c056080000000000000000000000000000000000000000000000023fe6950302120108500a80a0074aa3550005c156080a7505e440ccd8b20b1240e395a04188f12e098b1437077b1b1694c302120108500a80a0074aa3550005c056080000000000000000000000000000000000000000000000023fe694c302120108500a80a0074aa2554005c056080084ada2185e671e305148c29127681c37c0c81056c544b3283691410a020118500ac020074aa15504aa0015c00000000000000000000000000000000000000000000000023fe691410a020110500ac0a0074aa15505aa0015c002f38185592088a8cd48dc23a601235661a1e5628408ba549a9495c302120108500a80a0074aa3550005c056080000000000000000000000000000000000000000000000023fe4958302120108500a80a0074aa3550005c1560814b78462224b0344ee621a0321e408e11508a74adac703e193f29dc30a020100500a80a0074aa155003d000bc00000000000000000000000000000000000000000000000023fe29d430a020100500a80a0074aa155003d000bc00000000000000000000000000000000000000000000000023fe2998102020118500ac0a4074aa05504aa0155400000000000000000000000000000000000000000000000023fe2998102020110500ac0a4074aa05505aa01554016e328650260f69e28604822a51038e2e510cf605a012dbce7b299410a020118500ac020074aa15504aa0015c00000000000000000000000000000000000000000000000023fe299410a020110500ac0a0074aa15505aa0015c0000000000000000000000000000000000000000000000001bfe2990102020118500ac0a4074aa15505aa04554008f184e542e0e8b52c508063a608311432ada0645e27062edbf295c302120108500a80a0074aa3550005c056080000000000000000000000000000000000000000000000023fe2958302120108500a80a0074aa3550005c1560816848c02685c679d9151490200e9596237c0c8105cc537735b22918102020118500ac0a4074aa15504aa0155400000000000000000000000000000000000000000000000023fe2918102020110500ac0a4074aa15505aa015540"⟩
def reply (i : ℕ) : Bool := frcN (table.word i) (Flexible.ticket Whole.census)
theorem v : allBelow reply 0 = true := by decide +kernel
theorem v0 : allBelow (fun i => reply (0+i)) 25 = true := by decide +kernel
theorem v25 : allBelow (fun i => reply (25+i)) 1 = true := by decide +kernel
theorem valid : Flexible.accepted table Whole.census = true :=
  show allBelow reply 26 = true from
  (Slices.join 25 1 26 rfl (Slices.join 0 25 25 rfl v v0) v25)

def data0 : Packet := ⟨2,hex% "7695c30a120108500a80a0074aa3554007c116087695c302120108500a80a0074aa3554003c15708"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "5695c302120108500a80a0074aa3554007c15608"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨6,hex% "8691c10a021110520ac0a4074aa055068215aa807695c302120108500ac0a0074aa3414155c0aa105695c302120108500a80a0074aa35541528015c85695c302120108500a80a0074aa3554142c055488695c30a120108500a80a0074aa3414117c0aa108695c302120108500a80a0074aa3554017c15208"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "8695c302120118500ac0a0074aa05506821155c0"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "86998102120118500ac0a4074aa15505a8055540"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨2,hex% "8699c10a120118500a80a0074aa15505a80117c08699c102120118500ac0a0074aa15505a80155c0"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨2,hex% "8699c10a021110520a80a0074aa15505a8010bc88699c10a121110500a80a0074aa15505a8010fc0"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "76998102020118500ac0a4074aa15505aa055540"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "5699c102020118500ac0a4074aa15505aa015540"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "4699c10a020118500ac0a0074aa15505aa0115c0"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨6,hex% "7699c10a021110520a80a0074aa155058140aac88699c10a021110520a80a0074aa15505a9000bc886998102021110520ac0a4074aa15505aa8554008699c10a021110500a80a0074aa15505aa0107c88699c10a021118500a80a0074aa15505aa0107c08699c10a021118500ac0a0074aa15505aa0105c0"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨2,hex% "8699c10a021110500a80a0074aa15505a5002bc88699c10a021110500a80a0074aa15505ac000fc8"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "8699c10a021110500a80a0074aa15505a5402ac8"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "8699c10a021110500a80a0074aa155058540aac8"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "769dc10a021110500a80a0074aa15501a5402ac8"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨4,hex% "769dc30a021110500a80a0074aa155002ac12548869dc10a021110500a80a0074aa15501ac000fc8769dc10a021110500a80a0074aa15501ad000bc8869dc10a021110500a80a0074aa15501a5002bc8"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "769dc30a020110500a80a0074aa155002ac13548"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨3,hex% "869dc30a021110500a80a0074aa155012e0007c8869dc30a021110500a80a0074aa155012d000bc8869dc30a020110500a80a0074aa155002bc13508"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨1,hex% "169dc30a020110500a80a0074aa155013d000bc8"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def data19 : Packet := ⟨1,hex% "869dc30a020110500a80a0074aa155013c000fc8"⟩
theorem hit19 : Packet.valid table data19 = true := by decide +kernel

def data20 : Packet := ⟨1,hex% "869dc30a020110500a80a0074aa155013e0007c8"⟩
theorem hit20 : Packet.valid table data20 = true := by decide +kernel

def data21 : Packet := ⟨5,hex% "869dc30a120110500a80a0074aa155011a8015c8869dc302120110500a80a0074aa155000fc15c08869dc30a120110500a80a0074aa155000bc11d08869dc30a020110500a80a0074aa155013a8015c8769dc30a020110500a80a0074aa155013a0017c8"⟩
theorem hit21 : Packet.valid table data21 = true := by decide +kernel

def data22 : Packet := ⟨2,hex% "869dc302120110500a80a0074aa155014ac05548869dc30a120110500a80a0074aa155011e0007c8"⟩
theorem hit22 : Packet.valid table data22 = true := by decide +kernel

def data23 : Packet := ⟨3,hex% "769dc302120110500a80a0074aa155015e0007c8869dc302120110500a80a0074aa155015a0017c8169dc302120110500a80a0074aa155015a8015c8"⟩
theorem hit23 : Packet.valid table data23 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20,data21,data22,data23]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append ((single data18 hit18).append ((single data19 hit19).append ((single data20 hit20).append ((single data21 hit21).append ((single data22 hit22).append (single data23 hit23))))))))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 50 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S018.C012
