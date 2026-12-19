import T18.VectorBlocks

/-! Retain original block-local slot witnesses from the earlier common
price tables when completing partially covered blocks. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector
open CAP CAP.Enum Queue FamilyGroup
set_option Elab.async false

def same (b : Block) (r : FamilyGroup.Record) :=
  (Nat.beq r.block.n b.n && Nat.beq r.block.graphs b.graphs) && Nat.beq r.block.tags b.tags

theorem same_of {b : Block} {r : FamilyGroup.Record} (h : same b r = true) :
    r.block = b := by
  let ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hn,hg⟩ := Bool.and_eq_true_iff.mp hp
  have ext (x y : Block) (hn : x.n = y.n) (hg : x.graphs = y.graphs) (ht : x.tags = y.tags) :
      x = y := by
    cases x
    cases y
    simp only [Block.mk.injEq]
    exact ⟨hn,hg,ht⟩
  exact ext _ _ (Nat.beq_eq.mp hn) (Nat.beq_eq.mp hg) (Nat.beq_eq.mp ht)

theorem share {b : Block} {xs : List FamilyGroup.Record}
    (h : KronBatch.Valid xs) (hb : allList (same b) xs = true) :
    Covers b (xs.flatMap FamilyGroup.Record.indices) := by
  intro i hi
  obtain ⟨r,hr,hri⟩ := List.mem_flatMap.mp hi
  have he : r.block = b := same_of ((allList_iff _ _).mp hb r hr)
  have hs : Staged (key r.block i) :=
    KronBatch.covered (h r hr) (List.mem_map.mpr ⟨i,hri,rfl⟩)
  rw [he] at hs
  exact simple hs

#print axioms share
end Thomson18.Whole.Factor.Permute.Vector
