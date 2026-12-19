import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 174093 through 174132 of forest segment 85 (13 roots,
walk cost 629). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S085.C005
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨8,hex% "1bfe6954302120140500a00e829c8235421178055202061a14c6adc5790e00a451044e95b14d138b0419e11932403c6954302120140500a00e829c8035421178055201e823407309c38aa0b4958139629704861c18b13d0a035d70786954302120140500a00e828caa3542103805508000000000000000000000000000000000000000000000001bfe6954302120140500a00e828c823542117805520000000000000000000000000000000000000000000000001bfe695030a120140500a00e829c8235421178055200ad4814c245cf3402838c4b519098300d790678ac412ba0806b695030a120140500a00e828c8235421178055201a71ad2f72222600c40a8b04818b89dc26aa05091e819bb7c836944302120140500a00e828caa354204b8055080000000000000000000000000000000000000000000000023fe295030a120140500a00e829c803542117805520"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨4,hex% "76954302120140500a00e829caa354210b81550886954302120140500a00e829caa354200b815d087695430a120140500a00e829caa354200b811d0886954302020140500a00e829caa354217d000b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "76954302120140500a00e829caa354200f815c08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "8695430a120140500a00e829c0a354211f8454207695430a120140500a00e829ca2354211f80152086954302120140500a00e829caa354210f815408"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "7695430a120140500a00e829c82354211f805520"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "76954302120140500a00e829c82354215f80552086954302120140500a00e829c8a354215f8054207695430a120140500a00e829caa354211a801588"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "76954302120140500a00e829caa354214b805508"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append (single data5 hit5))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 13 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S085.C005
