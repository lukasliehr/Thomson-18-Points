import T18.DrawingEmbedWire

/-! Route the two copies of the padded 156-bit graph6 payload to both
triangular parts of the 18 by 18 matrix. A single finite origin test
justifies the 324 bit positions, including the zero diagonal.
Adapted from the 17-site MapDecode module. -/
noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex vertex edge allV allPairs allPairs_sound)
namespace Thomson18.Generation.Packed.Unpack
open Switch

def switches6 : List (ℕ × ℕ) := [
  (1,0x4444555555555555555555555555555555555555555114054055001550015540005554000555500000),
  (2,0x22222033332333002203333333333332333333300000221311011220133323312231111110111122222),
  (4,0x8000c0c070b08080a0d0e0e020303070b0b0f0f0c0c010e0b030d0a0d0b0b0a05070f0a0d0e030e0e01),
  (8,0x7600430000002e00b7001a00db001b00bf00ff00ff008f005900de00bb00a5005b00e9004300040096),
  (16,0x4789000051930000efe30000bf3b0000bfff0000ffff0000243e0000a381000096230000c10c00000f4e),
  (32,0x6891000000000009d86f2a100000000c5a1ff130000000085a1df0100000000e33b0f15000000008f8e9c51),
  (64,0xe1114e4c1b52f2ec000000000000000062b9114c210cf2000000000000000000981635206e8f7fa1),
  (128,0x878852000250004c1c87b0a164a90d12000000000000000000000000000000006031194c390ef2a08560cf139a5600ff),
  (256,0x878852000250004c1c87b0a164a90d1260110c4c1902f2a00268011280040001),
  (128,0x878852000250004c1c87b0a164a90d120000000000000000000000000000000000000000000000000000000000000000),
  (64,0xe5184e4c5a52d2ec0000000000000000e318424c0150f24c00000000000000000000000000000000),
  (32,0x68910000000000085a1df010000000085774028000000007065e43c00000000408204200000000000000000),
  (16,0x478900000000000000030000a71f00004a210000580a0000bdca0000942f0000a50d0000290d00000000),
  (8,0xf700030000000300130058003800f7000a004c007e00a9005400b000470002008c00410024009b0000),
  (4,0x80c00000000030307000403030e020900060605010b0408020f08030b0a080b0c0d0c010c0e050a0000),
  (2,0x22000000000322233222000002333311130200010003200323230332010003023323130302000000000),
  (1,0x555545555400004000455544555440004400445544455444004440444544445444400000)]

def mix : List (ℕ × ℕ) → ℕ → ℕ
  | [],x => x
  | (d,m)::l,x => frcN (swapWord x d m) (mix l)

def routeIndex : List (ℕ × ℕ) → ℕ → ℕ
  | [],j => j
  | (d,m)::l,j => peer d m (routeIndex l j)

def isolated (e : ℕ × ℕ) := Nat.beq (Nat.land e.2 (Nat.shiftLeft e.2 e.1)) 0

theorem mix_sound (l : List (ℕ × ℕ)) (ok : allList isolated l = true) (x j : ℕ) :
    (mix l x).testBit j = x.testBit (routeIndex l j) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨d,m⟩ := e
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    have ne : m &&& (m <<< d) = 0 := Nat.eq_of_beq_eq_true head
    let i := routeIndex l j
    rw [mix,show ∀ (x : ℕ) (f : ℕ → ℕ), frcN x f = f x from fun _ _ => rfl,ih tail,routeIndex]
    change (swapWord x d m).testBit i = x.testBit (peer d m i)
    rw [peer]
    split_ifs with h k
    · refine swap_forward h (fun t => ?_)
      have z := congrArg (fun z : ℕ => z.testBit i) ne
      simpa [Nat.testBit_and,Nat.testBit_shiftLeft,h,t] using z
    · exact swap_back (Bool.eq_false_iff.mpr h) k.1 k.2
    · exact swap_idle (Bool.eq_false_iff.mpr h)
        (fun t => Bool.eq_false_iff.mpr fun f => k ⟨t,f⟩)

def loc (i j : Vertex) := 155 - (i.val + j.val*(j.val-1)/2)
def origin (i j : Vertex) :=
  if Nat.blt i.val j.val then loc i j
  else if Nat.blt j.val i.val then 156 + loc j i else 312 + i.val

set_option maxHeartbeats 3000000 in
theorem certified : allList isolated switches6 = true ∧
    allPairs (fun i j => Nat.beq (routeIndex switches6 (18*i.val+j.val)) (origin i j)) = true :=
  by decide +kernel

def copies (g : Graph) := Nat.lor (plain g) (Nat.shiftLeft (plain g) 156)
def decode (g : Graph) := mix switches6 (copies g)
def valid (g : Graph) := Nat.beq (matrix g) (decode g)

theorem origin_bit (g : Graph) (i j : Vertex) :
    (copies g).testBit (origin i j) = edge g i j := by
  change ((g % 2^156) ||| ((g % 2^156) <<< 156)).testBit _ = _
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  unfold edge origin
  split_ifs with h k
  · have l : loc i j < 156 := by unfold loc;omega
    rw [decide_eq_true l,decide_eq_false (not_le.mpr l),Bool.true_and,Bool.false_and,
      Bool.or_false,upper_test]; rfl
  · have l : loc j i < 156 := by unfold loc;omega
    rw [decide_eq_false (show ¬156 + loc j i < 156 by omega),
      decide_eq_true (show 156 + loc j i ≥ 156 by omega),Nat.add_sub_cancel_left,decide_eq_true l,
      k,Bool.false_and,Bool.true_and,Bool.true_and,Bool.false_or,Bool.true_and,upper_test];rfl
  · rw [decide_eq_false (show ¬312 + i.val < 156 by omega),
      decide_eq_false (show ¬312 + i.val - 156 < 156 by omega)]
    simp [Bool.eq_false_iff.mpr k]

theorem sound {g : Graph} (h : valid g = true) : layout g = true := by
  have t (i j : Vertex) : (matrix g).testBit (18*i.val+j.val) = edge g i j := by
    rw [Nat.eq_of_beq_eq_true h,decode,mix_sound switches6 certified.1,
      Nat.eq_of_beq_eq_true (allPairs_sound certified.2 i j),origin_bit]
  unfold layout allPairs allV
  refine (allBelow_iff _ _).mpr (fun i _ => (allBelow_iff _ _).mpr fun j _ => ?_)
  apply beq_iff_eq.mpr
  rw [← t,slot_eq,Nat.testBit_eq_decide_div_mod_eq]
  exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])



def dictionary : Bank → Bool
  | .leaf g => valid g
  | .branch _ lo hi => dictionary lo && dictionary hi

theorem layouts (b : Bank) (ok : dictionary b = true) : b.layouts = true := by
  induction b with
  | leaf g => exact sound ok
  | branch _ a b l r =>
    have h := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨l h.1,r h.2⟩

def test (b : Bank) (n : ℕ) (w : Wire.Item) :=
  valid w.key && allBelow (fun j =>
    match w.links[j]? with
    | none => false
    | some d => Wire.choices b w.key n (vertex j) d) n

theorem batch {b : Bank} {n : ℕ} {src : List Wire.Item}
    (h : allList (test b n) src = true) : Wire.Checked b n src :=
  fun w hw =>
    have e := Bool.and_eq_true_iff.mp ((allList_iff _ _).mp h w hw)
    Bool.and_eq_true_iff.mpr ⟨sound e.1,e.2⟩

#print axioms layouts
#print axioms batch
end Thomson18.Generation.Packed.Unpack
