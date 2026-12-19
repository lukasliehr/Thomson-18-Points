import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 230154 through 230214 of forest segment 112 (17 roots,
walk cost 3227). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S112.C196
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨4,hex% "17fe69d4302120140500a00caa9ca8007c14800541818d224235016589a07721e2394238452b7088643d806aa2f4ea69d4302120140500a00caa98a8007c1480054180000000000000000000000000000000000000000000000013fe69d4302120140500a00caa94aa007c14800541822c5a00a811e5705a230ce98ad272c1ec038234284433535cd369d4302120140500a00caa84aa007c148005418"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "669d4302120140500a00eaa9caa007c148105418"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "869d430a120140500a00eaa9c82087c114105520"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "769d4302120140500a00ea09caa087c15410aa40"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "769d4302120140500a00eaa9c0a087c154145420"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨1,hex% "669d4302120140500a00eaa9c02087c154145520"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "769d4302120140500a00eaa9c82087c154105520"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "769d4302120140500a00eaa9caa0870154100790"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨4,hex% "769d430a121140500a00eaa9c020870455200790769d430a121140500a00ea09c82087c0aa405520869d4302121140500a00eaa9c82087c154005520869d4302121140500a00eaa9c0a087c154045420"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "769d430a120140500a00eaa9c0a00fc118145420769d430a121140500a00eaa9c820870055200790"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "769d430a120140500a00eaa9c8200fc118105520"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨1,hex% "769d4302100140500a00ea89caa00fc158112a40"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨2,hex% "769d4302120140500a00eaa9ca200fc158101520769d4302120140500a00eaa9caa00bc158100a18"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append (single data11 hit11))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 17 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S112.C196
