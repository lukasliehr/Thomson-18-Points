import T18.OrderedFusedSound

/-! Fill a prior block from two lists of original census positions.
The first list belongs to a freshly checked partial packet. The
second list has a proof of exclusion for each of its own graph keys.
A final packed marker check is mandatory even if both lengths match. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Prior
open CAP CAP.Enum Queue
set_option Elab.async false
set_option maxHeartbeats 350000

def Seen (b : Block) (xs : List ℕ) : Prop := Done (xs.map (key b))

theorem covers {b : Block} {xs : List ℕ} (h : Seen b xs) : Covers b xs :=
  fun i hi => h (key b i) (List.mem_map_of_mem hi)

theorem add {b : Block} {xs ys : List ℕ} (h : Seen b xs) (g : Seen b ys) :
    Seen b (xs ++ ys) := by
  unfold Seen
  rw [List.map_append]
  exact together h g

theorem core {r : FamilyGroup.Record} (h : FamilyGroup.Verified r) :
    Seen r.block r.indices :=
  of_staged fun _ hi => FamilyGroup.covered h hi

theorem kron {r : FamilyGroup.Record} (h : FamilyGroup.KronBatch.Verified r) :
    Seen r.block r.indices :=
  of_staged fun _ hi => FamilyGroup.KronBatch.covered h hi

/-- Low twelve bits are the census position. Higher bits give a lookup
index in a specific earlier theorem's list of excluded graphs. -/
def slotOf (r : ℕ) := Nat.land r 4095
def sourceIndex (r : ℕ) := Nat.shiftRight r 12

def agrees (b : Block) (source : List ℕ) (r : ℕ) :=
  match source[sourceIndex r]? with
  | some g => Nat.beq g (key b (slotOf r))
  | none => false

theorem agrees_mem {b : Block} {src : List ℕ} {r : ℕ} (h : agrees b src r = true) :
    key b (slotOf r) ∈ src := by
  unfold agrees at h
  cases e : src[sourceIndex r]? with
  | none => simp only [e,Bool.false_eq_true] at h
  | some g =>
    have he : g = key b (slotOf r) := Nat.beq_eq.mp (by simpa only [e] using h)
    rw [← he]
    exact List.mem_of_getElem? e

theorem select {b : Block} {src refs : List ℕ}
    (hd : Done src) (ha : allList (agrees b src) refs = true) :
    Seen b (refs.map slotOf) := by
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  exact hd _ (agrees_mem ((allList_iff (agrees b src) refs).mp ha r hr))

theorem merge {b : Block} {fresh previous : List ℕ}
    (hf : Done (fresh.map (key b))) (hp : Seen b previous)
    (hm : OrdinaryBatch.marked b (fresh ++ previous) = true) : Complete b :=
  indexed (covers (add (b := b) (xs := fresh) hf hp))
    (by rw [← OrdinaryBatch.marks_eq]; exact hm)

theorem receipt {u : OrdinaryBatch.Packet} {old : List ℕ}
    (hf : Done (OrdinaryBatch.keys u)) (hp : Seen u.parameters.b old)
    (hm : OrdinaryBatch.marked u.parameters.b (OrdinaryBatch.ids u.batches ++ old) = true) :
    Ready [u.parameters.b] :=
  Vector.chunk (merge (b := u.parameters.b) (fresh := OrdinaryBatch.ids u.batches) hf hp hm)

theorem fused (hc : ∀ X, Competitive X → Cover.Constraints X)
    {u : OrdinaryBatch.Packet} {old : List ℕ}
    (hf : OrdinaryBatch.Fused.Paid u) (hp : Seen u.parameters.b old)
    (hm : OrdinaryBatch.marked u.parameters.b (OrdinaryBatch.ids u.batches ++ old) = true) :
    Ready [u.parameters.b] :=
  receipt (u := u) (OrdinaryBatch.Fused.done hc hf) hp hm

theorem standard (hc : ∀ X, Competitive X → Cover.Constraints X)
    {u : OrdinaryBatch.Packet} {old : List ℕ}
    (hf : OrdinaryBatch.Paid u) (hp : Seen u.parameters.b old)
    (hm : OrdinaryBatch.marked u.parameters.b (OrdinaryBatch.ids u.batches ++ old) = true) :
    Ready [u.parameters.b] :=
  receipt (u := u) (OrdinaryBatch.done hc hf) hp hm

#print axioms select
#print axioms receipt
#print axioms fused
#print axioms standard
end Thomson18.Whole.Factor.Permute.Vector.Prior
