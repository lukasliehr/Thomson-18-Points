import T18.DrawingEmbedThrough15Part00
import T18.DeleteForestFront16384

/-!
Build a prefix of the final generation dictionary directly from the
deletion certificates. No graph or matrix literals are repeated.
A 64-key leaf group ignores the 320 tag bits. All assertions about the
matrix and all alignment statements are proved parametrically.
-/
noncomputable section
namespace Thomson18.Generation.Through18
open CAP
open _root_.Thomson18.Generation.Packed
open _root_.Thomson18.Generation.Through15 (BankOK)
open _root_.Thomson18.Deletion.Forest
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

structure Represents (b : Bank) (xs : List Graph) (n : ℕ) : Prop where
  valid : BankOK b n
  keys : b.list.map plain = xs

theorem Represents.join {x y : Bank} {xs ys : List Graph} {m n : ℕ}
    (l : Represents x xs m) (r : Represents y ys n) :
    Represents (.branch m x y) (xs ++ ys) (Nat.add m n) :=
  ⟨Through15.BankOK.join l.valid r.valid,by rw [Bank.list,List.map_append,l.keys,r.keys]⟩

def decorate (g : Graph) := plain g + Unpack.decode g * 2^156

theorem decorate_plain (g : Graph) : plain (decorate g) = plain g := by
  change (plain g + Unpack.decode g * 2^156) % 2^156 = _
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (show plain g < 2^156 from
    Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem decorate_layout (g : Graph) : layout (decorate g) = true := by
  apply Unpack.sound
  have read : matrix (decorate g) = Unpack.decode g := by
    change ((plain g + Unpack.decode g * 2^156) >>> 156) = _
    rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (show plain g < 2^156 from Nat.mod_lt _ (Nat.two_pow_pos _)),Nat.zero_add]
  unfold Unpack.valid
  rw [read]
  simp only [Unpack.decode,Unpack.copies,decorate_plain,Nat.beq_eq]

def tree (size : ℕ) (leaf : ℕ → Bank) : ℕ → ℕ → Bank
  | 0,i => leaf i
  | d+1,i => .branch (2^d * size) (tree size leaf d i) (tree size leaf d (i+2^d))

theorem tree_valid (size : ℕ) (leaf : ℕ → Bank) (keys : ℕ → List Graph)
    (valid : ∀ j, Represents (leaf j) (keys j) size) (d start : ℕ) :
    Represents (tree size leaf d start) ((List.range' start (2^d)).flatMap keys) (2^d*size) := by
  induction d generalizing start with
  | zero => simpa [tree] using valid start
  | succ d ih =>
    rw [tree,pow_succ,Nat.mul_two,Nat.add_mul,← List.range'_append_1,List.flatMap_append]
    exact (ih start).join (ih (start+2^d))

def group (w : ℕ) : Bank := tree 1 (fun i => .leaf (decorate (Range.key w i))) 6 0

theorem group_valid (w : ℕ) : Represents (group w) (Range.keys w) 64 := by
  have one (i : ℕ) : Represents (.leaf (decorate (Range.key w i))) [Range.key w i] 1 := by
    refine ⟨⟨rfl,decorate_layout _,rfl⟩,?_⟩
    have lt : Range.key w i < 2^156 := slot_lt _ _ _
    rw [Bank.list,List.map_singleton,decorate_plain]
    exact congrArg (fun x => [x]) (Nat.mod_eq_of_lt lt)
  have all := tree_valid 1 (fun i => .leaf (decorate (Range.key w i)))
    (fun i => [Range.key w i]) one 6 0
  have eq (s : List ℕ) : (s.flatMap fun i => [Range.key w i]) = s.map (Range.key w) := by
    induction s <;> simp [*]
  rw [← List.range_eq_range',eq] at all
  exact all

def readWord (ws : List ℕ) (j : ℕ) := ws[j]?.getD 0

def part (ws : List ℕ) (d : ℕ) : Bank := tree 64 (fun j => group (readWord ws j)) d 0

theorem part_valid (ws : List ℕ) (d : ℕ) (len : ws.length = 2^d) :
    Represents (part ws d) (ws.flatMap Range.keys) (2^d*64) := by
  have read : (List.range (2^d)).map (readWord ws) = ws := by
    rw [← len]
    apply List.ext_getElem
    · simp
    · intro i _ h
      rw [List.getElem_map,List.getElem_range,readWord,List.getElem?_eq_getElem h]
      rfl
  have eq := congrArg (fun xs : List ℕ => xs.flatMap Range.keys) read
  change ((List.range (2^d)).map (readWord ws)).flatMap Range.keys = _ at eq
  rw [List.flatMap_map] at eq
  rw [← eq]
  have t := tree_valid 64 (fun j => group (readWord ws j))
    (fun j => Range.keys (readWord ws j)) (fun _ => group_valid _) d 0
  rw [← List.range_eq_range'] at t
  exact t

noncomputable def prefix2048 : Bank := part Front2048.words 5
theorem represents2048 : Represents prefix2048 Front2048.keys 2048 :=
  part_valid Front2048.words 5 (by decide +kernel)

noncomputable def prefix3072 : Bank := .branch 2048 prefix2048 (part Front3072.words 4)
theorem represents3072 : Represents prefix3072 Front3072.keys 3072 :=
  represents2048.join (part_valid Front3072.words 4 (by decide +kernel))

noncomputable def prefix4096 : Bank := .branch 3072 prefix3072 (part Prefix.words 4)
theorem represents4096 : Represents prefix4096 Prefix.keys 4096 :=
  represents3072.join (part_valid Prefix.words 4 (by decide +kernel))

noncomputable def prefix6144 : Bank := .branch 4096 prefix4096 (part Front6144.words 5)
theorem represents6144 : Represents prefix6144 Front6144.keys 6144 :=
  represents4096.join (part_valid Front6144.words 5 (by decide +kernel))

noncomputable def prefix8192 : Bank := .branch 6144 prefix6144 (part Front8192.words 5)
theorem represents8192 : Represents prefix8192 Front8192.keys 8192 :=
  represents6144.join (part_valid Front8192.words 5 (by decide +kernel))

noncomputable def prefix10240 : Bank := .branch 8192 prefix8192 (part Front10240.words 5)
theorem represents10240 : Represents prefix10240 Front10240.keys 10240 :=
  represents8192.join (part_valid Front10240.words 5 (by decide +kernel))

noncomputable def prefix12288 : Bank := .branch 10240 prefix10240 (part Front12288.words 5)
theorem represents12288 : Represents prefix12288 Front12288.keys 12288 :=
  represents10240.join (part_valid Front12288.words 5 (by decide +kernel))

noncomputable def prefix14336 : Bank := .branch 12288 prefix12288 (part Front14336.words 5)
theorem represents14336 : Represents prefix14336 Front14336.keys 14336 :=
  represents12288.join (part_valid Front14336.words 5 (by decide +kernel))

noncomputable def prefix16384 : Bank := .branch 14336 prefix14336 (part Front16384.words 5)
theorem represents16384 : Represents prefix16384 Front16384.keys 16384 :=
  represents14336.join (part_valid Front16384.words 5 (by decide +kernel))

theorem prefixOK16384 : Through15.BankOK prefix16384 16384 := represents16384.valid
theorem prefixCount16384 : prefix16384.count = 16384 := prefixOK16384.2.2
theorem prefixKeys16384 :
    prefix16384.list.map Packed.plain = Deletion.Forest.Front16384.keys :=
  represents16384.keys

#print axioms prefixOK16384
#print axioms prefixCount16384
#print axioms prefixKeys16384
end Thomson18.Generation.Through18

