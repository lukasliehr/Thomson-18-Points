import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 229744 through 229746 of forest segment 112 (3 roots,
walk cost 786). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C061
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "1bfe69d4302020140500a00eaa9c88015c174105420150608c41956d8b927785003c06643d312848d5316e1020e03d69d4302020140500a00eaa988a015c15410542020951cad731eb89100184463c52b6290f815c0698611131a4d669d4302020140500a00eaa9888015c1541054200a3519d16416f2240811c2d6290d02d2f3104e89e030942485b69d4302020140500a00eaa948a015c154105420111194e020969629af819c180c8129d26445a272dea0339601069d4302020140500a00ea09ca8017c17400aa400e04add053c48184862b5910314d105cb7a224194e93437080969d4302020140500a00ea098aa017c17400aa4014f4188208ce9741ab8958019a072849143d2e1354c5816600669d4302020140500a00ea094aa017c17400aa4000d3bc8870e22805853296949dcb81422031e3235483470ac6069d4302020140500a00ea094aa015c15410aa400ce128a0185277a20c6ae24094f01904e499116816f5305586569d4302020140500a00e809ca8017c17400aa401c2615f15c0cd09c081a48a629b143d60110c9704703941e82069d4302020140500a00e8094aa017c17400aa401ed6020b1a8912b8c83a4224362683d8a110653a5600ba15c2f69d4302020140500a00ca098aa017c17400aa4007149808809ea72da4604a782d2728cc87b00e0922a13479c6069d4302020140500a00ca094aa017c17400aa400073446c691c5786024292b714e95b00208e0f429a4345fa86b69d4102020140500a00ea098aa017c17400aa4014589d2e6bd9032c23208087a14c5a4d1681c780c822848484e69d4102020140500a00ea094aa017c17400aa40000000000000000000000000000000000000000000000001bfe69d4102020140500a00e8094aa017c17400aa400084c4aa811e3709a13998b72d272840c7c0626a9062444505568d4302020140500a00ea098aa017c17400aa40"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "869d4302020140500a00eaa9caa007c174102818"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "769d4302020140500a00eaa9c8a017c174105420"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302020140500a00ea09caa017c17410aa40"⟩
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
end Thomson18.Deletion.Images.Fall.S112.C061
