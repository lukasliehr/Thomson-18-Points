import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 403931 through 404233 of forest segment 197 (39 roots,
walk cost 2219). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S197.C004
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "1bfe4990102028140500e852aa8da12d505500117080e2691697b9111b005328304016a799a262623238f0096bf8484990102028140500e850aa8da10d505500117081c40a8508adec38cc06a0a95b1311a14e008e50c0cd790e1c594914112120108400e852a8900fb6805a80147000000000000000000000000000000000000000000000000013fe4914112120108400e852a8900fb6805a8005700"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74990112120108400e852aa900fb6805a8055700"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "64994112120108400e852aa900fb6805a8015700"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "8499411a120108400e852aa900fb6805a801170074994112120100400e852aa900fb6805a8015f00"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7499411a120100400e852aa900fb6805a8011f00"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "849d411a021100420e852a8900fb6801ab002a4084994112020108400e852aa900fb6805aa01570084990112020108420e852aa900fb6805aa055500"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "7619c11a120100400e852aa900fad40540111f00"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "8619c11a021108420e852aa900fa540540110a18"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨5,hex% "869dc312020100400e852aa900f8158135115008869dc312020100400e852aa900f8158035117008869dc31a020100400e852a0900f895011710aa40869dc11a020100400e852a0900f855819510aa40869dc11a020100400e852a8900f8558195102a40"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "769dc31a020100400e852a0100f815813510aa60"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨9,hex% "849d4302128148500e852aa89a014051570010b0649d4302128140500e852aa89a1140514a0057088499410a028140500e852aa89a114055aa0117087499410a028148500e852aa89a114055aa01170084994102028148500e852aa89a114055aa0157007499010a029148520e852aa89a114055aa055000849d4302128140500e052aa95010a504d0a05710749d4302128140500e052aa9d0102f81481450a0869dc312100100400e852a8900f80f8158112a40"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "74894102028148500e852aa85a12d504c0315700"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨1,hex% "74990102028148500e852aa8da12d50550011708"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "74880102028148520e852aa85a12d5055504c038"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "74994102028148500e852aa8da02d501570210a0"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def data14 : Packet := ⟨1,hex% "74994102028148500e852aa89a02d501570290a0"⟩
theorem hit14 : Packet.valid table data14 = true := by decide +kernel

def data15 : Packet := ⟨7,hex% "849d410a028140500e852aa8da00d501171210a0849d410a028140500e852a88da10d50117102a407499410a028140500e852aa8da12c8001710aa188499410a028140500e852aa89a02d501171290a07499410a028140500e852aa8da02d501171210a07499410a028148500e852aa89a02d501170290a08499410a028148500e852aa8da02d501170210a0"⟩
theorem hit15 : Packet.valid table data15 = true := by decide +kernel

def data16 : Packet := ⟨2,hex% "849d430a028140500e852a08da1095011710aa40749d410a028140500e852aa8da10da002b100518"⟩
theorem hit16 : Packet.valid table data16 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13,data14,data15,data16]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append ((single data13 hit13).append ((single data14 hit14).append ((single data15 hit15).append (single data16 hit16)))))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 39 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S197.C004
