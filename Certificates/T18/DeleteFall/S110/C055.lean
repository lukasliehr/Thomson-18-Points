import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 226211 through 226213 of forest segment 110 (3 roots,
walk cost 699). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S110.C055
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨11,hex% "2094119153c6e03427114cb645483340b83c811392329ced48369dc10a021140500a00e8a84aa0d2002e1003880000000000000000000000000000000000000000000000023fe69dc10a021140500a00e8a84aa0d2002e000388000000000000000000000000000000000000000000000001ffe69dc10a021140500a00e8a84aa0d0002e1007880000000000000000000000000000000000000000000000023fe69dc10a021140500a00e8a84aa0d0002e1003880000000000000000000000000000000000000000000000013fe69dc10a021140500a00e2a84aa0d2002e1003881242bc4870d40806265b58729dcb104698b0047c14d3218e18e69dc10a021140500a00e2a84aa0d2002e0003881ac5bc06395c488e0252121395c98c1e30896c520c403475c1969dc10a021140500a00e2a84aa0d0002e10078814b681e914071238a7604c8429a678e116008129d2b139ff90269dc10a021140500a00e2a84aa0d0002e1003881cd3916f4c1111b0061142a42991819a05a5e4138e309455ca469dc10a021140500a00e2a84aa092002e1003880cd28a0e3c42c02c6a2212f5340c820c40897178cae49dbc48569dc10a021140500a00e2a84aa056000b9005180000000000000000000000000000000000000000000000023fe69dc10a021140500a00caa90a8056000b900518"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669dc10a021140500a00eaa94aa0d2002e100788"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "669dc10a021140500a00eaa94aa0d6000b900518"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "669dc10a021140500a00eaa94aa0d6800b800918"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append (single data2 hit2)))

def current := packets.flatMap Packet.keys
theorem size : current.length = 3 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S110.C055
