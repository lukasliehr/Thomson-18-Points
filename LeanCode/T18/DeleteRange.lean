import T18.DeleteFrames
import T18.DrawingEmbedPacked

/-!
A production split dictionary already stores all graph keys. A range
therefore needs only one five-bit tag per dictionary entry. The ranges
can be checked independently and then joined by their endpoints.
-/

noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (vertex)
open Thomson18.Generation.Packed (Bank plain)
namespace Thomson18.Deletion.Strip

def Window (bank : Bank) (l r : ℕ) (rest : List Graph) :=
  ∀ (xs : List Whole.Block) i g, l ≤ i → i < r → bank.lookup i = some g →
    Refine.Answer xs (plain g) ∨ plain g ∈ rest

namespace Window

def enabled (tags i : ℕ) := Nat.blt (slot 5 tags i) 18

def item (bank : Bank) (l tags i : ℕ) :=
  match bank.lookup (l+i) with
  | none => false
  | some g => tagged (plain g) (slot 5 tags i)

def check (bank : Bank) (l n tags : ℕ) := allBelow (item bank l tags) n

def residual (bank : Bank) (l n tags : ℕ) :=
  ((List.range n).filter fun i => !enabled tags i).map fun i =>
    plain ((bank.lookup (l+i)).getD 0)

variable {bank : Bank} {l m n r tags : ℕ} {a b : List Graph}

theorem checked (h : check bank l n tags = true) :
    Window bank l (l+n) (residual bank l n tags) :=
  fun xs i g lo hi found =>
    have pos : i-l < n := by omega
    have hit : bank.lookup (l+(i-l)) = some g :=
      (congrArg bank.lookup (Nat.add_sub_of_le lo)).trans found
    if on : enabled tags (i-l) = true then
      have raw := (allBelow_iff _ _).mp h (i-l) pos
      have term : tagged (plain g) (slot 5 tags (i-l)) = true :=
        by simpa only [item,hit] using raw
      Or.inl (tagged_ok xs (key := plain g) (g := plain g)
        (tag := slot 5 tags (i-l)) rfl on term)
    else
      Or.inr (List.mem_map.mpr ⟨i-l,List.mem_filter.mpr
        ⟨List.mem_range.mpr pos,by simp [on]⟩,by simp [hit]⟩)

theorem append (left : Window bank l m a) (right : Window bank m r b) :
    Window bank l r (a++b) :=
  fun xs i g lo hi hit =>
    if t : i < m then (left xs i g lo t hit).imp_right fun e => List.mem_append.mpr (.inl e)
    else (right xs i g (le_of_not_gt t) hi hit).imp_right fun e => List.mem_append.mpr (.inr e)

theorem finish (h : Window bank 0 r a) (good : bank.good = true) (count : bank.count = r) :
    Reduction (bank.list.map plain) a :=
  fun xs _ hg =>
    have ⟨q,hq,eq⟩ := List.mem_map.mp hg
    have ⟨i,hit⟩ := List.mem_iff_getElem?.mp hq
    have ⟨pos,_⟩ := List.getElem?_eq_some_iff.mp hit
    have step := h xs i q (Nat.zero_le _) (pos.trans_eq (bank.length.trans count))
      ((bank.correct good i).trans hit)
    eq ▸ step

#print axioms checked
#print axioms finish
end Window
end Thomson18.Deletion.Strip

