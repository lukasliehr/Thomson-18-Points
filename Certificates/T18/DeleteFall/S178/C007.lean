import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 365248 through 365883 of forest segment 178 (28 roots,
walk cost 1398). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S178.C007
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨5,hex% "23fe6918112128158020e01e8509140d4045500a8200000000000000000000000000000000000000000000000023fe690c112128158000e01e8509542d400550141080000000000000000000000000000000000000000000000023fe411c11a128140000e01e850d542d40540110f000000000000000000000000000000000000000000000000023fe411c112128140000e01e850d542d40540111f000000000000000000000000000000000000000000000000017fe2914102128158420e01e850d5012825a8005500"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "86994102028158420e01e85055432825aa01550086994102128158400e01e85055432825a8015700"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "7699410a029150420e01e85051432825ab00a820"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "869dc312028150400e01e8505540b40058101f088699c11a028150420601e8505542c0811580ab1076998112128158420601e8505542d40551001588"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨8,hex% "86910102128158420e01e850d5432825a805550086954312128150400e01e850d54328001f01580886954112128150400e01e850d5432801a8015f008495431a028150400e01e850c14328113f04a82084914112128158400e01e850d5432815a80157008495431a028150400e01e850950328113f020a308605c31a028150400e01e850c142e0113f00a8307605c31a028150400e01e8509502e0113f060a20"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "66914102128158420e01e850d5432825a8015500"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨8,hex% "6611c11a128150400e01e850d542d40540111f008611c112128158420e01e850d542d405401155008695430a028150400e01e850d54328213b00150886954102128158400e01e850d5432821a80157008691410a029150420e01e850d54328258300aa087691410a029150420e01e850d1432825ab00a82086914102028158420e01e850d5432825aa01550086914102128158400e01e850d5432825a8015700"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨4,hex% "8691c112128158420e01e850d542d4005501410886918112128150400e01e850d542d4054b00550876918112128158420601e850d542d4055100158846918112128158420e01e850d142d4055500a820"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "7691c112128158400e01e850d542d40055014308"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append (single data7 hit7))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 28 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S178.C007
