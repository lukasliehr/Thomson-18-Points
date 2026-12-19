import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 226055 through 226078 of forest segment 110 (7 roots,
walk cost 840). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S110.C029
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨10,hex% "1c80314f8a5a238cc40acb0581914b84d540e5090c81bc9242c69dc10a120140500a00caa90aa0d4001a0017880ad040ee89981589432212f5b80c824e5089aa88c8643f3c43169dc102120140500a00eaa90aa0d40007805c080677862c3344e0408a4152b699e85300408e0b1162971df288269dc102120140500a00e2a84aa0d4000f8154080ad0a9118398659c820246f62c0a824ee134c88942478f0042869dc102120140500a00e2a84aa0d40007815c0816c801c629c8d1c44f5212133c8d442230894c5a4e503885c8669dc102120140500a00caa90aa0d4000f8154080000000000000000000000000000000000000000000000017fe69dc102120140500a00caa90aa0d40007815c080ad040ee89981589432212f5b80c824e5089aa88c8643d160d369dc102120140500a00caa90aa0d40007805c080000000000000000000000000000000000000000000000023fe69dc102120140500a00c8a90aa0d40007805c08000000000000000000000000000000000000000000000001ffe69dc102120140100a00caa90aa0d4000f8154080000000000000000000000000000000000000000000000023fe695c102120140500a00caa90aa0d40007805c08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769dc10a020140500a00eaa94aa0d4011d100b88"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨2,hex% "769dc102120140500a00eaa94aa0d4010b815508769dc10a120140500a00eaa94aa0d4000b811d08"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769dc10a120140500a00eaa94aa0d4000f811c08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "669dc102120140500a00eaa94aa0d4000f815c08"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "669dc10a120140500a00eaa94aa0d4011a001788769dc10a120140500a00eaa94820d4011f805520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append (single data4 hit4)))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 7 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S110.C029
