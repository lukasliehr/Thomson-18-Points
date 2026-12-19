import T18.FactorCover

/-! Sparse, complete dispatch. Every matching tag has a payload at exactly
the corresponding graph word. The witness format is local to the checker. -/
namespace Thomson18.FactorReplay
open CAP CAP.Enum Whole
noncomputable section

/-- Packed payload: 450 sixteen-bit entries, offset by 32768. The remaining
lanes store the 153 hints, the two bit matrices, and the block-local index. -/
def position (w : ℕ) := w >>> 9072

def run (g w : ℕ) :=
  frcN (w &&& mask 7200) fun raw =>
  frcN ((w >>> 7200) &&& mask 1224) fun h =>
  frcN ((w >>> 8424) &&& mask 324) fun a =>
  frcN ((w >>> 8748) &&& mask 324) fun s =>
  frcN (FactorFast.expand6 raw) fun x =>
    verify g a s h x

def test (b : Block) (w : ℕ) :=
  run (key b (position w)) w

def Checked (b : Block) : Prop :=
  ∀ i, i < b.n → tag b i = 11 → ∃ w, run (key b i) w = true

def CheckedAll (bs : List Block) : Prop := ∀ b ∈ bs, Checked b

theorem test_eq (b : Block) (w : ℕ) : test b w = run (key b (position w)) w := rfl

theorem finish (b : Block) (xs : List ℕ)
    (h : covers b (xs.map position) = true) (hc : allList (test b) xs = true) :
    Checked b :=
  fun i hi ht =>
    let ⟨w,hw,he⟩ := List.mem_map.mp (covered h i hi ht)
    ⟨w,(congrArg (fun i => run (key b i) w) he.symm).trans ((test_eq b w).symm.trans ((allList_iff _ _).mp hc w hw))⟩

theorem finish_empty (b : Block) (h : covers b [] = true) : Checked b :=
  finish b [] h rfl

theorem combine_tests {b : Block} {xs ys : List ℕ}
    (hx : allList (test b) xs = true) (hy : allList (test b) ys = true) :
    allList (test b) (xs ++ ys) = true :=
  (allList_iff _ _).mpr fun w hw =>
    (List.mem_append.mp hw).elim ((allList_iff _ _).mp hx w) ((allList_iff _ _).mp hy w)

theorem collect (bs : List Block) (n : ℕ) (he : bs.length = n)
    (h : ∀ i : Fin n, Checked (FactorFast.blockAt bs i.val)) :
    CheckedAll bs :=
  fun b hb =>
    let ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hb
    let hn : i < n := he ▸ hi
    let e : FactorFast.blockAt bs i = b := by simp [FactorFast.blockAt,List.getD,hi,eq]
    e ▸ h ⟨i,hn⟩

theorem merge {xs ys : List Block} (hx : CheckedAll xs) (hy : CheckedAll ys) :
    CheckedAll (xs ++ ys) :=
  fun b hb => (List.mem_append.mp hb).elim (hx b) (hy b)

end
end Thomson18.FactorReplay

