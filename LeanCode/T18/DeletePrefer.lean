import T18.DeletePilot

/-!
Break ties in a minimum-score completion by a relabelling-invariant
statistic of the two endpoints. A new completion can start at the
original terminal atlas. Its length and final degree sum are forced.
-/

noncomputable section
open Thomson18.Drawing Finset
open scoped Classical
namespace Thomson18.Deletion.Refine

variable {T A : Atlas} {n : ℕ} {x u y v : Label}

def width : ℕ := 2^64
def mix (k : ℕ) := k*k+k

def startValue (A : Atlas) (i : Label) := A.degree i + 32 * A.penalty i
def update (A : Atlas) (f : Label → ℕ) (i : Label) :=
  ((∑ j ∈ A.nbr i, mix (f j)) + 33*f i) % width

/-- Only the relative order when primary scores are equal matters.
The modulus is part of the definition. Equal values retain both moves. -/
def secondary (A : Atlas) (x y : Label) :=
  let f := update A (update A (startValue A))
  (f x + f y) % width

def Best (A : Atlas) (x y : Label) : Prop :=
  ∀ a b c d, A.Allowed a b c d → A.score x y = A.score a c →
    secondary A x y ≤ secondary A a c

theorem Best.rev (h : Best A x y) : Best A y x :=
  fun a b c d ok eq =>
    have s : secondary A y x = secondary A x y :=
      congrArg (fun i => i % width) (Nat.add_comm _ _)
    s.trans_le (h a b c d ok ((symm_score A x y).trans eq))

theorem pick (hs : A.Sphere) (hn : A.pending.Nonempty) :
    ∃ x u y v, A.Cut x u y v ∧ A.Least x y ∧ Best A x y :=
  let ok (r : ℕ) := ∃ a b c d, A.Cut a b c d ∧ A.Least a c ∧ r = secondary A a c
  have ⟨i,j,k,l,cut,least⟩ := hs.select hn
  have ex : ∃ r, ok r := ⟨_,i,j,k,l,cut,least,rfl⟩
  have ⟨a,b,c,d,s,m,e⟩ := Nat.find_spec ex
  ⟨a,b,c,d,s,m,fun x u y v q eq =>
    have other : A.Least x y := fun t i w j h => eq.symm.trans_le (m t i w j h)
    e.symm.trans_le (Nat.find_min' ex
      (show ok (secondary A x y) from ⟨x,u,y,v,⟨hs,q⟩,other,rfl⟩))⟩

inductive Path (T : Atlas) : Atlas → ℕ → Prop where
  | start : Path T T 0
  | erase {A : Atlas} {x u y v : Label} {n : ℕ} (s : A.Cut x u y v)
      (m : A.Least x y) (h : Best A x y) (path : Path T (A.split x u y v) n) :
      Path T A (n+1)

theorem Path.original (path : Path T A n) : T.Reverse A n :=
  Path.rec (motive := fun B j _ => T.Reverse B j)
    .start (fun s m _ _ ih => .erase s m s.can_delete ih) path

/-- Rebuild by induction on the number of quadrangles. -/
theorem complete : ∀ (n : ℕ) (A : Atlas), A.Sphere → A.pending.card = 4*n →
    ∃ T : Atlas, T.Sphere ∧ T.Pure ∧ Path T A n
  | 0,A,hs,count =>
    have pure : A.Pure := fun x u e =>
      (hs.short _ _ e).resolve_right fun box =>
        have pos := card_pos.mpr (show A.pending.Nonempty from
          ⟨(x,u),Atlas.mem_pending.mpr box⟩)
        Nat.not_lt_zero _ (pos.trans_eq count)
    ⟨A,hs,pure,.start⟩
  | n+1,A,hs,count =>
    have ⟨x,u,y,v,s,m,h⟩ := pick hs (card_pos.mp (by omega))
    have prev := s.pending_card
    have ⟨T,sphere,pure,path⟩ := complete n (A.split x u y v) s.sphere_split (by omega)
    ⟨T,sphere,pure,.erase s m h path⟩

theorem data (t : Seed T) (path : T.Reverse A n) :
    A.Sphere ∧ A.pending.card = 4*n :=
  have empty : T.pending = ∅ :=
    eq_empty_of_forall_notMem fun ⟨i,j⟩ h =>
      have ⟨_,_,q⟩ := Atlas.mem_pending.mp h
      have ⟨_,tri⟩ := t.triangular _ _ q.a.edge
      q.not_tri t.sphere.toRegular tri
  Atlas.Reverse.rec (motive := fun B j _ => B.Sphere ∧ B.pending.card = 4*j)
    ⟨t.sphere,by simp [empty]⟩
    (fun s _ _ _ ih =>
      have prev := s.pending_card
      ⟨s.sphere,by omega⟩)
    path

/-- The root can change. The target, depth and degree sum do not. -/
theorem restart (t : Seed T) (hn : n ≤ 5) (path : T.Reverse A n) (env : A.Envelope 0) :
    ∃ B, Seed B ∧ Path B A n :=
  have ⟨sphere,count⟩ := data t path
  have ⟨B,hs,pure,r⟩ := complete n A sphere count
  have lift : A.Envelope (5-n) :=
    ⟨fun i => (env.1 i).trans (by omega),env.2.1,env.2.2.trans (by omega)⟩
  have budget : B.Envelope 5 := Nat.sub_add_cancel hn ▸ r.original.bounds (5-n) lift
  have sum := (r.original.degree_sum.trans path.degree_sum.symm).trans t.darts
  ⟨B,⟨hs,pure,budget,sum⟩,r⟩

#print axioms restart
end Thomson18.Deletion.Refine
