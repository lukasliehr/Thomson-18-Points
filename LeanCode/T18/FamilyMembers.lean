import T18.FamilyKernel
import T18.WholeParts.Part024

noncomputable section
namespace Thomson18.Whole.Factor.FamilyCheck
open CAP CAP.Enum Queue FamilyArithmetic
set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option Elab.async false

def block : Block := blocks24.getD 7 ⟨0,0,0⟩
def p0 : List Nat := [0, 2, 3, 525, 526, 530, 531, 548]
theorem v0 : allList (accepted masks block) p0 = true := by decide +kernel
def p8 : List Nat := [557, 613, 619, 756, 761, 764, 765, 767]
theorem v8 : allList (accepted masks block) p8 = true := by decide +kernel
def p16 : List Nat := [768, 788, 789, 790, 791, 792, 795, 796]
theorem v16 : allList (accepted masks block) p16 = true := by decide +kernel
def p24 : List Nat := [799, 801, 802, 803, 807, 808, 814, 818]
theorem v24 : allList (accepted masks block) p24 = true := by decide +kernel
def p32 : List Nat := [819, 821, 822, 831, 832, 834, 835, 836]
theorem v32 : allList (accepted masks block) p32 = true := by decide +kernel
def p40 : List Nat := [875, 879, 880, 881, 925, 929, 940, 943]
theorem v40 : allList (accepted masks block) p40 = true := by decide +kernel
def p48 : List Nat := [944, 946, 947, 948, 950, 952, 953, 954]
theorem v48 : allList (accepted masks block) p48 = true := by decide +kernel
def p56 : List Nat := [959, 960, 961, 962, 964, 965, 966, 967]
theorem v56 : allList (accepted masks block) p56 = true := by decide +kernel
def p64 : List Nat := [968, 969, 977, 1020, 1042, 1043, 1044, 1045]
theorem v64 : allList (accepted masks block) p64 = true := by decide +kernel
def p72 : List Nat := [1047, 1048, 1049, 1050, 1051, 1052, 1113, 1116]
theorem v72 : allList (accepted masks block) p72 = true := by decide +kernel
def p80 : List Nat := [1121, 1122, 1149, 1150, 1293, 1297, 1303]
theorem v80 : allList (accepted masks block) p80 = true := by decide +kernel

def Good (xs : List Nat) := ∀ i ∈ xs, accepted masks block i = true
theorem join {a b : List Nat} (h : Good a) (k : Good b) : Good (a ++ b) :=
  fun i hi => (List.mem_append.mp hi).elim (h i) (k i)
theorem part {a : List Nat} (h : allList (accepted masks block) a = true) : Good a :=
  (allList_iff _ _).mp h
def indices := (p0 ++ (p8 ++ (p16 ++ (p24 ++ (p32 ++ (p40 ++ (p48 ++ (p56 ++ (p64 ++ (p72 ++ p80))))))))))
theorem paid : Good indices := (join (part v0) (join (part v8) (join (part v16) (join (part v24) (join (part v32) (join (part v40) (join (part v48) (join (part v56) (join (part v64) (join (part v72) (part v80)))))))))))

def keys := setOf block indices
theorem count : keys.length = 87 ∧ keys.Nodup := by decide +kernel
#print axioms paid
#print axioms count
end Thomson18.Whole.Factor.FamilyCheck
