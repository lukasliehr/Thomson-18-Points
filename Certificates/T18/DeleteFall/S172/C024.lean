import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 353551 through 354001 of forest segment 172 (24 roots,
walk cost 1922). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S172.C024
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1ffe41d440a228140400e01d7019a850500b5002b08000000000000000000000000000000000000000000000001ffe415450a228140400e01d701d8850501b5002b00000000000000000000000000000000000000000000000001ffe415450a228140400e01d701d885050195002b08000000000000000000000000000000000000000000000001ffe415450a228140400e01d701d8850500b5002b0816589c0f5412c418612344e7a9801222b49dc680ca123693048415450a228140400e01d700da850501b5002b001677944d64510228061a42e521e062e261260471c6d0941082c415450a228140400e01d700da850501b4002b081868104e6c52b414613a80f53c0c5c50249c70338ad206d1038415450a228140400e01d700da850501a5002b080000000000000000000000000000000000000000000000013fe415450a228140400e01d700da850500b5002b081868104e6c52b414613a80f53c0c5c50249c70338ad205c10e2415450a228140400e01d700d8850501b5002b00000000000000000000000000000000000000000000000001bfe415450a228140400e01d700d2850501b5002b000c18104e5a1a78a40553c6c3bc4c48163329112382d8143e1a1415450a228040400e01d700da850501b5002b00000000000000000000000000000000000000000000000001bfe415450a228040400e01d700da850501b4002f080c18104e5a1a78a40553c6c3bc4c48163329112382d8143eda1415450a228040400e01d700da850501b4002b08"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨1,hex% "7615010a229150400e01d701ca835401af015040"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨1,hex% "74150102229150420e01d701ca835411ab015440"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨1,hex% "7415410a229150400e01d701ca835411a5002b08"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "64154302228150400e01d701ca8354102b017508"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨3,hex% "861d0502228150420a01d301ca80d401d5410b90861d0502229150420a01d301ca80d401d4410b9086150702328150400e01d701ca8350010f405448"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨3,hex% "761d450a229150400e01d701ca80d2802b002118861d450a228150400e01d701ca80d28114102b10761d0502229150420a01d301ca80d481d4400b90"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨1,hex% "761d450a228150400e01d701ca80da802b002118"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨1,hex% "661d470a228150400e01d701ca80158021113508"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨1,hex% "761d470a228150400e01d701ca80158035113008"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def data9 : Packet := ⟨1,hex% "661d4702228150400a01d701ca80168174100b90"⟩
theorem hit9 : Packet.valid table data9 = true := by decide +kernel

def data10 : Packet := ⟨4,hex% "841d050a229140420e01d701da850501ab015040841d470a328110400401d701da8503411b001588861d0702328150400e01d701c0802f8148545420861d4702228150400a01d701ca80968154100b90"⟩
theorem hit10 : Packet.valid table data10 = true := by decide +kernel

def data11 : Packet := ⟨4,hex% "741d450a229140400e01d701da850501a5002b08841d450a229140420e01d701d0850501ab045420841d050a229140420e01d601da850501ab055040841d0502229140420e01d701da850501ab015440"⟩
theorem hit11 : Packet.valid table data11 = true := by decide +kernel

def data12 : Packet := ⟨1,hex% "841d450a228140400e01d701da850501b5002b08"⟩
theorem hit12 : Packet.valid table data12 = true := by decide +kernel

def data13 : Packet := ⟨1,hex% "841d450a228140400e01d701da850501b4002f08"⟩
theorem hit13 : Packet.valid table data13 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8,data9,data10,data11,data12,data13]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append ((single data8 hit8).append ((single data9 hit9).append ((single data10 hit10).append ((single data11 hit11).append ((single data12 hit12).append (single data13 hit13))))))))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 24 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S172.C024
