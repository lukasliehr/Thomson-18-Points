import T18.PriorCatalog
import T18.PriorBridge
import T18.VectorHold

/-! Reuse only exclusions with the identical census graph word. The
catalog is allowed to be incomplete. The missing slots still have
to come from an independently certified ordinary packet. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Prior.Catalog
open FamilyGroup Queue
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def Good (ss : List Slice) : Prop := ∀ s ∈ ss, Seen s.b s.ids

theorem pair {xs ys : List Slice} (h : Good xs) (g : Good ys) : Good (xs ++ ys) :=
  fun s hs => (List.mem_append.mp hs).elim (h s) (g s)

theorem priorKeys {ss : List Slice} (h : Good ss) (b : Block) :
    Seen b (ss.flatMap (takeFor b)) := by
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hi
  unfold takeFor at hm
  split at hm
  next he =>
    have e : key b i = key s.b i :=
      congrArg (fun n => unpack n i) (Nat.beq_eq.mp he)
    rw [e]
    exact h s hs _ (List.mem_map_of_mem hm)
  next => exact False.elim (List.not_mem_nil hm)

theorem familyGood : Good families := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact (List.mem_append.mp hr).elim
    (fun h => core (Pilot.valid r h))
    (fun h => kron (KronBatch.Cohort.checked r h))

theorem tritGood (hc : ∀ X, Competitive X → Cover.Constraints X) : Good trits := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  rcases List.mem_append.mp ha with h | h
  · exact Tiny.Ordinary.done hc _ (List.mem_flatMap.mpr
      ⟨a,h,List.mem_map_of_mem (f := Tiny.Ordinary.graphOf a) hr⟩)
  · exact Tiny.Hold.done hc _ (List.mem_flatMap.mpr
      ⟨a,h,List.mem_map_of_mem (f := Tiny.Hold.ofWord a) hr⟩)

theorem oneSample (r : Tiny.SpanSample.Input) :
    (fromSample r).ids.map (key (fromSample r).b) = [Tiny.SpanSample.readKey r] :=
  by cases r <;> rfl

theorem sampleGood (hc : ∀ X, Competitive X → Cover.Constraints X) :
    Good calibration := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  unfold Seen
  rw [oneSample]
  intro g hg
  rw [List.mem_singleton.mp hg]
  exact Tiny.SpanSample.done hc _ (List.mem_map_of_mem hr)

theorem earlyKeys : early.map (fun a => key a.1 a.2) = Tiny.pilot := by decide +kernel

theorem earlyGood (hc : ∀ X, Competitive X → Cover.Constraints X) : Good (early.map single) := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  change Done [key a.1 a.2]
  intro g hg _ X hx hr
  have hp : g ∈ Tiny.pilot := by
    rw [← earlyKeys,List.mem_singleton.mp hg]
    exact List.mem_map_of_mem ha
  exact Tiny.exclude hp hx (hc X hx) hr

theorem perm {b : Block} {xs : List ℕ} (h : Done (Permute.keys b xs)) :
    Seen (switchedSlice b xs).b (switchedSlice b xs).ids := by
  change Done ((xs.map Permute.pos).map (key b))
  rw [List.map_map]
  exact h

private theorem left {xs ys : List ℕ} (h : Done (xs ++ ys)) : Done xs :=
  fun g hg => h g (List.mem_append.mpr (.inl hg))

private theorem right {xs ys : List ℕ} (h : Done (xs ++ ys)) : Done ys :=
  fun g hg => h g (List.mem_append.mpr (.inr hg))

private theorem cons {s : Slice} {ss : List Slice} (h : Seen s.b s.ids) (g : Good ss) :
    Good (s :: ss) :=
  fun t ht => (List.mem_cons.mp ht).elim (fun e => e.symm ▸ h) (g t)

theorem permGood : Good permutations :=
  cons (s := switchedSlice P00.block P00.xs)
    (perm (b := P00.block) (xs := P00.xs) (left Progress.fine))
    (cons (s := switchedSlice P01.block P01.xs)
      (perm (b := P01.block) (xs := P01.xs) (left (right Progress.fine)))
      (cons (s := switchedSlice P02.block P02.xs)
        (perm (b := P02.block) (xs := P02.xs) (right (right Progress.fine)))
        (show Good [] from fun _ h => nomatch h)))

theorem firstGood : Good [baseFamily] :=
  cons (s := baseFamily) (of_staged Families.group)
    (show Good [] from fun _ h => nomatch h)

theorem previous (hc : ∀ X, Competitive X → Cover.Constraints X) : Good all :=
  pair familyGood (pair (tritGood hc) (pair (sampleGood hc)
    (pair (earlyGood hc) (pair permGood firstGood))))

theorem known (hc : ∀ X, Competitive X → Cover.Constraints X) (b : Block) :
    Done ((slots b).map (key b)) := priorKeys (previous hc) b

theorem finish (hc : ∀ X, Competitive X → Cover.Constraints X)
    {u : OrdinaryBatch.Packet} (h : Done (OrdinaryBatch.keys u))
    (hm : OrdinaryBatch.marked u.parameters.b
      (OrdinaryBatch.ids u.batches ++ slots u.parameters.b) = true) :
    Ready [u.parameters.b] :=
  receipt (u := u) (old := slots u.parameters.b) h (known hc _) hm

#print axioms known
#print axioms finish
end Thomson18.Whole.Factor.Permute.Vector.Prior.Catalog
