import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 236944 through 237219 of forest segment 115 (36 roots,
walk cost 2851). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S115.C093
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨34,hex% "1bfe61c430a021140540a00eaa8ca82e0102e0003880000000000000000000000000000000000000000000000023fe61c430a021140540a00e2a8ca82e0102e0003880000000000000000000000000000000000000000000000017fe61c4302020140540a00eaa8ca82e0102f817400000000000000000000000000000000000000000000000001bfe61c4302020140540a00eaa8ca82e0102b81740814573061301648a60879da23946f0b9313104b821a06297604361c4302020140540a00eaa8ca82e0102b815408000000000000000000000000000000000000000000000001bfe61c4302020140540a00eaa8ca22e0102f8174000ac0060b53c9169c461a5c8435413c18b100c48a46573c03c8861c4302020140540a00e8a8ca82e0102f8174000000000000000000000000000000000000000000000000023fe61c4302020140540a00e8a8ca82e0102b815408000000000000000000000000000000000000000000000001bfe61c410a021140540a00eaa88a82e0112b8605200af63447321c982a235808129e0973c664298b8848d009f143361c410a021140540a00e8a88a82e0112b8605200000000000000000000000000000000000000000000000023fe61c410a021140540a00e8a88a82e0112b8604200cc009516bd103ac242a46e621405c0cd124f11902e2bd1b86b61c4102020140540a00eaa8ca82e0102f8174000293900a5b60e8890530dec3a4285016c815e3238468b7cc5bf61c4102020140540a00e8a8ca82e0102f8174001c86ac0950de2806263958429d31785cb640641014833666c7861c0302021140540a00eaa8ca8260112b81541008a0898f741311ac062a0ed4298b034d0488241c4ee7972244861c0302021140540a00e8a8ca82e0112b8154100000000000000000000000000000000000000000000000023fe61c0302021140540a00e8a8ca82e0112b8054101826bc8130163822293a9c529dc17c5222186b035106284f01f61c0302021140540a00e2a8ca82e0112b8154100000000000000000000000000000000000000000000000023fe61c0302021140540a00e2a8ca82e0112b8054101a27ac81300e36222972a05285e389dc22192b035106284ec1f61c0302021140540a00e2a8ca82e0102f8154100000000000000000000000000000000000000000000000023fe61c0202021140540a00eaa8ca8260112b8154100000000000000000000000000000000000000000000000023fe61c0202021140540a00e2a8ca82e0112b8154100000000000000000000000000000000000000000000000023fe61c0202021140540a00e2a8ca82e0102f8154100000000000000000000000000000000000000000000000023fe61c0102021140540a00e8a8ca82e0112b8154100000000000000000000000000000000000000000000000023fe61c0102021140540a00e2a8ca82e0112b8154100000000000000000000000000000000000000000000000023fe618410a021140540a00e2a8ca82e011ac000f800000000000000000000000000000000000000000000000023fe618410a021140540a00e2a8ca82e011ac000b880000000000000000000000000000000000000000000000023fe6180302021140540a00e2a8ca82e0102f8154100000000000000000000000000000000000000000000000023fe614410a021140540a00eaa88a82e0112b860520000000000000000000000000000000000000000000000001bfe21c4302020140540a00eaa8ca82e0102f8174000000000000000000000000000000000000000000000000023fe21c4302020140540a00e8a8ca82e0102f8174000000000000000000000000000000000000000000000000023fe21c4302020140540a00e8a8ca82e0102b8154080000000000000000000000000000000000000000000000023fe21c4102020140540a00e8a8ca82e0102f8174000000000000000000000000000000000000000000000000023fe21c0302021140540a00eaa8ca8260112b81541000a199b05bcae0a448230f103148689703102e48de53c71118521c0302021140540a00e8a8ca82e0112b815410"⟩
def reply (i : ℕ) : Bool := frcN (table.word i) (Flexible.ticket Whole.census)
theorem v : allBelow reply 0 = true := by decide +kernel
theorem v0 : allBelow (fun i => reply (0+i)) 25 = true := by decide +kernel
theorem v25 : allBelow (fun i => reply (25+i)) 9 = true := by decide +kernel
theorem valid : Flexible.accepted table Whole.census = true :=
  show allBelow reply 34 = true from
  (Slices.join 25 9 34 rfl (Slices.join 0 25 25 rfl v v0) v25)

def data0 : Packet := ⟨1,hex% "869dc30a120140540a00ea084aa08f00aa400790"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769dc30a120140540a00eaa84aa08d0007901418"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "769dc302120140540a00ea084aa0a540aa405590769dc302120140540a00eaa848a0ad0054201790"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨2,hex% "869dc302120140540a00ea084aa0af00aa400790769dc302120140540a00ea084aa0ad00aa401790"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "769dc302120140540a00eaa84aa0ad0007901418"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769dc302120140540a00eaa84aa0ad0016100788"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "861c410a021140560a00eaa88a82e011ab860520761c410a021140560a40eaa88a82e011aa860520761c0102021140560a40eaa8caa2e011aa815410861c410a021140540a00eaa8caa2e011aa010788"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨4,hex% "861c430a021140540a00eaa8caa2e0102a012788861c410a020140540a00eaa8caa2e011bc000f88861c410a021140540a00eaa8caa2e011ae000788661c410a021140540a00eaa8caa2e011ac000f88"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨3,hex% "861c430a021140560a00eaa8c0a2e0112b805430861c430a021140560a00eaa88a82e0112b860520861c0302021140560a00eaa8caa2e0112b815410"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "761c4302020140540a00eaa8caa2e0102f817408"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨2,hex% "861c4302021140540a00eaa8caa2e0112f815400861c4302020140540a00eaa8caa2e0112f815408"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "661c0302021140540a00eaa8caa2e0112f815410"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "861c030a021140540a00eaa8caa2e0112f815010"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "761c430a021140540a00eaa88a82e0112f860520"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨2,hex% "761c430a021140540a00eaa8caa2e0112e000788761c430a021140540a00eaa8c0a2e0112f805430"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨2,hex% "761c430a020140540a00eaa8c0a2e0113f805430861c430a020140540a00eaa88a82e0113f860520"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨1,hex% "661c430a020140540a00eaa8caa2e0113e000788"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def data17 : Packet := ⟨1,hex% "861c430a020140540a00eaa8caa2e0113a001788"⟩
theorem hit17 : Packet.valid table data17 = true := by decide +kernel

def data18 : Packet := ⟨1,hex% "761c4302020140540a00eaa8caa2e0116a805588"⟩
theorem hit18 : Packet.valid table data18 = true := by decide +kernel

def data19 : Packet := ⟨1,hex% "761c4302020140540a00eaa8caa2e0116a005788"⟩
theorem hit19 : Packet.valid table data19 = true := by decide +kernel

def data20 : Packet := ⟨1,hex% "761c4302020140540a00eaa8caa2e0117a001788"⟩
theorem hit20 : Packet.valid table data20 = true := by decide +kernel

def data21 : Packet := ⟨2,hex% "861c4302020140540a00eaa8caa2e0117e000788761c4302020140540a00eaa8caa2e01178001f88"⟩
theorem hit21 : Packet.valid table data21 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16,data17,data18,data19,data20,data21]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append ((single data16 hit16).append ((single data17 hit17).append ((single data18 hit18).append ((single data19 hit19).append ((single data20 hit20).append (single data21 hit21))))))))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 36 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S115.C093
