import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 226231 through 226238 of forest segment 110 (4 roots,
walk cost 735). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S110.C061
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨7,hex% "1422450e7a6035818129ccd7256c014f1534411bd1021adb02b69dc10a020140500a00e8090aa0dc00aa400f90151481ab2307013c2e418e5820c46a99178c2202d272b93442169dc10a020140500a00e8090aa0da00aa402b900232b948388c06922b63e092844e38c8d0316979a0a8a2b281c69dc10a020140500a00e8090aa0da00aa400f900000000000000000000000000000000000000000000000023fe69dc10a020140500a00e8090aa0d800aa400f901422450f82563601a129cce72d8029d31534411bd102183c45a69dc10a020140500a00e8090aa0d600aa400f9018f6812b1c0912b828308ea42a067c580690233a5622b9e1c6c69dc10a020140500a00e8084aa0da00aa402b9018f6812b1c0912b828308ea42a067c580690233a5622b82a48569dc10a020140500a00e8084aa0da00aa400f90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869dc10a020140500a00eaa94aa09e81a0100b90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669dc10a020140500a00ea094aa0da00aa402f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669dc10a020140500a00ea094aa0de00aa400f90"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769dc10a020140500a00ea094aa0dc00aa401f90"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append (single data3 hit3))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 4 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S110.C061
