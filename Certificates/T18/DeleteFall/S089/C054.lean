import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 184024 through 184048 of forest segment 89 (11 roots,
walk cost 1025). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S089.C054
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨16,hex% "3392222bdb0619695050e6a14049ca3205e65ba0c14650c8b495450a221140560a00a8288aa35010a1802a880000000000000000000000000000000000000000000000013fe495450a221140460a00e8288aa35010a1802a880000000000000000000000000000000000000000000000023fe495450a220140540a00e8288aa350108b8114080e25c081301836a628729e52b8233a5e23122b0351062ab9c2f495450a220140540a00e8288a8350908b81940814c081d04c44d19c865a0af5300d44071588c4094e97b971cb3495450a220140540a00e8288a8350908b8114081ea8246e288205c4c4430ed33e2c008f070c25591aa4a3d11bd495450a220140540a00e8288a8150908f8194000000000000000000000000000000000000000000000000023fe495450a220140540a00e8288a8150908b8194080000000000000000000000000000000000000000000000023fe495450a220140540200e8288aa350108f8194000264a20d730eb1286503c910344b629067b930204a788f3accb495450a220140500a00e8288a8350908b8194080000000000000000000000000000000000000000000000023fe495450a220140500a00e8288a8150908f8194000eb105d16410d30123228af6280d42e022a62708c8f719b6c8e4954502221140560200e8288aa35010ab815400000000000000000000000000000000000000000000000001ffe491450a221140460a00e8288aa35011a1802a880000000000000000000000000000000000000000000000023fe491450a220140500a00e8288a8350908b8194080000000000000000000000000000000000000000000000023fe485450a220140540a00e8288a8350908b8194080000000000000000000000000000000000000000000000023fe485450a220140500a00e8288a8350908f8194000000000000000000000000000000000000000000000000023fe485450a220140500a00e8288a8350908b819408"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "74954502220140560a40e8288aa35091aa815500"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74954502221140560a40e8288aa35091aa815400"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨2,hex% "7495450a221140560a40e82880a35091aa8454208495450a221140560a40e8288a835011aa820530"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨4,hex% "8495450a221140560a00e82880a35091ab84542084954502221140560a00e8288aa35091ab8154008495450a220140540a00e8288aa35090ab8195088495450a221140540a00e8288aa35090ab818508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "8495450a221140560a00e8288aa35091a1802a88"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "4495450a220140540a00e8288aa35090af819408"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "74954502221140540a00e8288aa35091af815400"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append (single data6 hit6)))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 11 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S089.C054
