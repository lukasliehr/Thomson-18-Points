import T18.D5Coverage
import T18.D5Sound

/-! Cover whole census blocks by checked tag-10 slots. Partial groups
retain all of the existing family certificates for the other blocks. -/
noncomputable section
namespace Thomson18.Whole.Factor.Direct
open Queue
open scoped Classical
set_option Elab.async false

def Checked (b : Block) : Prop :=
  ∀ i, i < b.n → tag b i = 10 → Staged (key b i)
def CheckedAll (bs : List Block) : Prop := ∀ b ∈ bs, Checked b

theorem finish {b : Block} {xs : List ℕ} (v : Valid b xs) (h : covers b xs = true) :
    Checked b :=
  fun i hi ht => from_slot v (covered h i hi ht)

theorem join {xs ys : List Block} (l : CheckedAll xs) (r : CheckedAll ys) :
    CheckedAll (xs ++ ys) :=
  fun b hb => (List.mem_append.mp hb).elim (l b) (r b)

theorem one {b : Block} (h : Checked b) : CheckedAll [b] :=
  fun _ hb => (List.mem_singleton.mp hb).symm ▸ h

#print axioms finish
#print axioms join
end Thomson18.Whole.Factor.Direct
