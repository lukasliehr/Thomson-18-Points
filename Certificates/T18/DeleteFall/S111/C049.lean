import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 228665 through 228685 of forest segment 111 (8 roots,
walk cost 822). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C049
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨26,hex% "1ffe699410a021140500a00ea88caa292802a402b80000000000000000000000000000000000000000000000001bfe699410a021140500a00ea09ca82d200aa402b901314058a2ac9003c4e1b4e6820c41354c8bc205a46571e6b819699410a021140500a00ea098aa29200aa402b9016033c4a80d84895c16a0e93adc51a62c0082f3214d242dec39699410a021140500a00ea098aa0d200aa402b900000000000000000000000000000000000000000000000023fe699410a021140500a00ea098a829200aa402b9000c0c56311125819e7435ca71ca1141a048c864298b7c5494a8699410a021140500a00ea098a80d200aa402b900e162808689c67960488d69194e95bc2e032283104a8373587c699410a021140500a00ca89ca82c2802a402b901311996e6bd103a8241140c8214c581a68a4ee111e32877b8eb699410a021140500a00ca89ca82c2002a402b90171311cc3b47003c2a124a8820cd532241016f0b92329d3b99a699410a021140500a00ca898a82c2802a402b901d04054c6acf113c0919486440d15b14d23d201046771592873689410a021140500a00ea89ca82c2802a40ab8010f50d3123967019a1614506020a28d2f6c50612dc121efa48c689410a021140500a00ea88caa2c2802a40ab80000000000000000000000000000000000000000000000001ffe689410a021140500a00ea88ca22c2802a40ab8011019a2d3b84f0a4aa02c8c6c10a600443456e285e938c10031689410a021140500a00ea09ca82d200aa402b901d04014c6acd10bc4939065440d15b14d23c69008253b8e68dc689410a021140500a00ea09ca82c200aa402b901ca684108ac8f430c3388a95b1117995001c650a4827361a9aa689410a021140500a00ea09ca825200aa402b901403384978d648162161da829d6e08d316004f3214d242de839689410a021140500a00ea098aa2d200aa402b9011019a2c3b44e0bca90288b6c0c8530022456e285e938c1c90e689410a021140500a00ea098aa2c200aa402b900a3604107892e3350b3c48a1316833c80494678860a7377a5bc689410a021140500a00ea098aa25200aa402b9000d0bd831114589a074b90b395c283409184864298b7c5498a8689410a021140500a00ea098a82d200aa402b900a71a5101180f6b944645611310638c257360a891eb0240b99e689410a021140500a00e288caa2c2802a40ab800000000000000000000000000000000000000000000000023fe689410a021140500a00ca89ca82c2802a402b900000000000000000000000000000000000000000000000023fe689410a021140500a00ca89ca22c2802a40ab8012750d102b84f69801611710310a38c2f8b606589c92156d9ad689410a021140500a00ca88caa2c2802a40ab8016e204507b62c400c33952a4b1705222009c6513c8d719941a0689410a021140500200ea88caa2c2802a40ab800000000000000000000000000000000000000000000000023fe689410a021100500a00ea88caa2c2802a40ab800000000000000000000000000000000000000000000000023fe499410a021140500a00ca89ca82c2802a402b90"⟩
def reply (i : ℕ) : Bool := frcN (table.word i) (Flexible.ticket Whole.census)
theorem v : allBelow reply 0 = true := by decide +kernel
theorem v0 : allBelow (fun i => reply (0+i)) 25 = true := by decide +kernel
theorem v25 : allBelow (fun i => reply (25+i)) 1 = true := by decide +kernel
theorem valid : Flexible.accepted table Whole.census = true :=
  show allBelow reply 26 = true from
  (Slices.join 25 1 26 rfl (Slices.join 0 25 25 rfl v v0) v25)

def data0 : Packet := ⟨1,hex% "8699410a021140500a00ea29caa2c280a840ab90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699410a021140500a00ea89caa2d6002a400f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7699410a021140500a00ea89caa2d2002a402f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "6699410a021140500a00ea89caa2d2802a402b90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "6699410a021140500a00ea89caa2c2802a40ab90"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7699410a021140500a00ea09caa2d600aa400f90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "7699410a021140500a00ea09caa2d200aa402f90"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "8699410a021140500a00ea09caa2d680aa400b90"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 8 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C049
