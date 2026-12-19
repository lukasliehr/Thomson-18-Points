import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229326 through 229341 of forest segment 111 (6 roots,
walk cost 566). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S111.C103
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "1c36956f4c111230071182a42991799a05a48271e03097cdc2c69d4102021140500a00eaa98aa0560154000b902045098e7b5311ac0629c284456c534cf480441c0ee095414cd69d4102021140500a00eaa98a80560154000b90000000000000000000000000000000000000000000000001bfe69d4102021140500a00eaa94aa0560154000b90000000000000000000000000000000000000000000000001bfe69d4102021140500a00caa9ca80d60154000b90000000000000000000000000000000000000000000000001bfe69d4102021140500a00caa94aa0d60154000b900000000000000000000000000000000000000000000000013fe69d4102021140500a00caa94aa0560154000b900000000000000000000000000000000000000000000000023fe69d4102021140500a00caa94a80560154000b90090520c0185257adcc89da21c0e5090cf4b84d44560532c6c2d6994102021140500a00eaa98aa0d40154000f900000000000000000000000000000000000000000000000023fe6994102021140500a00caa9ca80d40154000f900000000000000000000000000000000000000000000000023fe6994102021140500a00caa98a80d40154000f902034acf15384f62081018ad6450a01dcb799a20960920e1f4b168d4102021140500a00eaa98aa0560154000b90"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "769d4102021140500a00eaa9caa0d60154000f90"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨3,hex% "769d410a021140500a00eaa9caa09281a0102b90869d410a021140500a00eaa9caa09681a0100b90869d410a021140500a00eaa9caa09601a0100f90"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "869d410a021140500a00ea89c820d7c02a405520769d410a021140500a00ea89c0a0d7c02a445420"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 6 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S111.C103
