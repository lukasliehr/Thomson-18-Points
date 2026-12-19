import T18.DeleteSlices
import CAPNumeral.Hex

/-! Deferred roots 94100 through 94197 of forest segment 45 (24 roots,
walk cost 965). The reply dictionary serves this chunk only. -/
noncomputable section
namespace Thomson18.Deletion.Images.Fall.S045.C053
open CAP CAP.Enum

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option profiler true
set_option profiler.threshold 2000

def table : Book := ⟨13,hex% "1ffe7118112120108520a40a85590523a812900aa2018e128904446d01c2b794c9530704448e02cc11352f29e1a8267118112120108520a40a85590123a812900aaa0000000000000000000000000000000000000000000000001ffe7118112120108520a40a85590123a8129008aa0000000000000000000000000000000000000000000000001bfe7118112120108520a40a85551526a012900a518000000000000000000000000000000000000000000000001bfe7118112120108520a40a85551526a012900a5081a84b0061386f24151395612190a8b8257c06c11d2b03426c817118112120108520a40a854d0123a812900aaa0000000000000000000000000000000000000000000000001bfe7118112120108500a40a85551526a012900a5080000000000000000000000000000000000000000000000023fe7118112120108500a40885551526a012900a50802a59dc2481e4816261b58829d2d105f0581c43206c8aa440ef7118112120108420a40a85590123a812900aaa006b138b12400f0a8e96190d6290e00e06204a26ae2f3a5f54747118112120108420a40a85551526a012900a51818a685004922582de619dc249ca17c4d05b44442860732e21947118112120108420a40a85551526a012900a5081e849065119475c22e0b1a029a24088e97c10a639ab182298783118112120108520a40a855d0123a812900aaa00000000000000000000000000000000000000000000000023fe3118112120108420a40a85551526a012900a508"⟩
theorem valid : Flexible.accepted table Whole.census = true := by decide +kernel

def data0 : Packet := ⟨2,hex% "67158312020100520a40a855d5522a012a85851077158312020100520a40a855d412ea812a802aa0"⟩
theorem hit0 : Packet.valid table data0 = true := by decide +kernel

def data1 : Packet := ⟨7,hex% "87158312120108520a40a855d0522a00aa25851087158312120108520a40a855d012ea80aa0082a887158312120108520a40a855c012ea8482a0aa0887158312120108520a40a855c0126a04aaa1851087158312120108520a40a855c0522a04aa25851087158312020100520a40a855d55268012a81951087158312020100520a40a855d5526a012a818510"⟩
theorem hit1 : Packet.valid table data1 = true := by decide +kernel

def data2 : Packet := ⟨3,hex% "87158312120108520a40a855d012ea80a0a02a8887158312120108520a40a855d0126a00aaa1851087158312120108520a40a855d0122a00aaa58510"⟩
theorem hit2 : Packet.valid table data2 = true := by decide +kernel

def data3 : Packet := ⟨1,hex% "77158312120108520a40a855d4122a002aa58510"⟩
theorem hit3 : Packet.valid table data3 = true := by decide +kernel

def data4 : Packet := ⟨2,hex% "87118112120108520a40a855d0527a812910aa2077158312120108520a40a855d4126a002aa18510"⟩
theorem hit4 : Packet.valid table data4 = true := by decide +kernel

def data5 : Packet := ⟨1,hex% "87118112120108520a40a855d0127a812910aaa0"⟩
theorem hit5 : Packet.valid table data5 = true := by decide +kernel

def data6 : Packet := ⟨3,hex% "87118112020108520a40a855d0127a812b10aaa087118112020108520a40a855d0527a812b10aa2077118112120108520a40a855d5526a012900a518"⟩
theorem hit6 : Packet.valid table data6 = true := by decide +kernel

def data7 : Packet := ⟨3,hex% "77118312020100520a40a855d5526a012a81a51087118312020100520a40a855d5522a012a85a51077118312020100520a40a855d012fa812a80aaa0"⟩
theorem hit7 : Packet.valid table data7 = true := by decide +kernel

def data8 : Packet := ⟨2,hex% "87118312120108520a40a855c0522a04aa25a51087118312020100520a40a855d55268012a81b510"⟩
theorem hit8 : Packet.valid table data8 = true := by decide +kernel

def packets : List Packet := [data0,data1,data2,data3,data4,data5,data6,data7,data8]

private theorem single (r : Packet) (h : Packet.valid table r = true) :
    Packet.Checked table [r] :=
  fun _ mem => (congrArg (Packet.valid table) (List.mem_singleton.mp mem)).trans h

theorem pass : Packet.Checked table packets :=
  ((single data0 hit0).append ((single data1 hit1).append ((single data2 hit2).append ((single data3 hit3).append ((single data4 hit4).append ((single data5 hit5).append ((single data6 hit6).append ((single data7 hit7).append (single data8 hit8)))))))))

def current := packets.flatMap Packet.keys
theorem size : current.length = 24 := by decide +kernel
theorem done : Done Whole.census current := pass.complete valid

#print axioms done
end Thomson18.Deletion.Images.Fall.S045.C053
