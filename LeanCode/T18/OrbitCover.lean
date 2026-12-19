import T18.StrongNumeric

/-! Omitting entire subtrees by a single relabelling. A cut boundary always
belongs to the upper child. This makes two complementary bounds disjoint even
when they meet at the same grid point. The original outer faces stay closed. -/
noncomputable section
namespace Thomson18.OrbitCover
open _root_.Thomson18.Tree
open Ordered (Move)
set_option maxHeartbeats 500000
set_option Elab.async false

def Owns (g : Grid) (x : Chords) (b : Box) :=
  Contains g x b ∧ ∀ i : Pair, (b i.val).2 < 32 → x i < g i (b i.val).2

variable {g : Grid} {x : Chords} {b c : Box} {Y : Configuration}

theorem root (hx : Contains g x full) : Owns g x full :=
  ⟨hx,fun _ h => False.elim ((Nat.lt_irrefl 32) h)⟩

theorem split (hb : Owns g x b) (i : Pair) (k : ℕ) :
    Owns g x (below b i.val k) ∨ Owns g x (above b i.val k) := by
  rcases lt_or_ge (x i) (g i k) with h | h
  · refine Or.inl ⟨below_contains hb.1 i k h.le,?_⟩
    intro j
    by_cases e : j = i
    · subst j; simp [below,h]
    · have n : j.val ≠ i.val := fun d => e (Fin.ext d)
      simpa only [below,Nat.beq_eq,n,if_false] using hb.2 j
  · refine Or.inr ⟨above_contains hb.1 i k h,?_⟩
    intro j
    by_cases e : j = i
    · subst j; simpa [above] using hb.2 i
    · have n : j.val ≠ i.val := fun d => e (Fin.ext d)
      simpa only [above,Nat.beq_eq,n,if_false] using hb.2 j

theorem locate {P : Nat → Box → Prop} {d n t base : ℕ}
    (hs : shape d n t b = true) (hp : Leaves P d n t b base) (hx : Owns g x b) :
    ∃ j c, P j c ∧ Owns g x c := by
  induction d generalizing b n t base
  · cases hp
  case succ d ih =>
    by_cases h : Nat.beq n 1 = true
    · exact ⟨base,b,by simpa only [Leaves,if_pos h] using hp,hx⟩
    · simp only [shape,Leaves,if_neg h,Bool.and_eq_true] at hs hp
      exact (split hx ⟨axis t,legal_axis hs.1⟩ (cut t)).elim
        (ih hs.2.1 hp.1) (ih hs.2.2 hp.2)

def Separate (g : Grid) (s : Move) (b c : Box) : Prop :=
  ∃ i : Pair,
    ((b (s.send i).val).2 < 32 ∧
      g (s.send i) (b (s.send i).val).2 ≤ g i (c i.val).1) ∨
    ((c i.val).2 < 32 ∧
      g i (c i.val).2 ≤ g (s.send i) (b (s.send i).val).1)

theorem disjoint {s : Move} (hs : s.valid = true)
    (h : Separate g s b c) (hb : Owns g (chord Y) b)
    (hc : Owns g (chord (Y ∘ labelMove s hs)) c) : False := by
  obtain ⟨i,h⟩ := h
  have he := chord_perm s hs Y i
  rcases h with h|h
  · exact (hb.2 _ h.1).not_ge ((h.2.trans (hc.1 i).1).trans_eq he)
  · exact (hc.2 _ h.1).not_ge ((h.2.trans (hb.1 _).1).trans_eq he.symm)

def Safe (g : Grid) (s : Move) (D : Box → Prop) :=
  ∀ b, D b → ∀ c, D c → Separate g s b c

def Hits (g : Grid) (D : Box → Prop) (b : Box) :=
  ∀ Y, Low Y → Owns g (chord Y) b → ∃ c, D c ∧ Owns g (chord Y) c

theorem exclude {s : Move} {D : Box → Prop}
    (hs : Stable g [] full s) (hD : Safe g s D) (hh : Hits g D full)
    (hy : Admissible Y) (hx : Contains g (chord Y) full) :
    U < energy Y := by
  by_contra! h
  have hl : Low Y := ⟨hy,h⟩
  obtain ⟨b,hb,hx'⟩ := hh Y hl (root hx)
  have h' := move hs (Y := Y) ⟨hl,(fun _ h => nomatch h),hx⟩
  obtain ⟨c,hc,hc'⟩ := hh _ h'.1 (root h'.2.2)
  exact disjoint hs.valid (hD b hb c hc) hx' hc'

def Charge (G : Strong.IntegerGrid) (D : Box → Prop) (_ : ℕ) (b : Box) :=
  D b ∨ Ordered.D6.Numeric G b

theorem hit_batch {G : Strong.IntegerGrid} {D : Box → Prop} {d n t j : ℕ}
    (hs : shape d n t b = true) (hp : Leaves (Charge G D) d n t b j) :
    Hits (Ordered.D6.realGrid G) D b :=
  fun Y hy hx =>
    let ⟨_,c,h,hc⟩ := locate hs hp hx
    h.elim (fun h => ⟨c,h,hc⟩) fun p =>
      False.elim (hy.2.not_gt (Ordered.D6.numerical_sound p hy.1 hc.1))

theorem hit_fork {D : Box → Prop} (i : Pair) (k : ℕ)
    (hl : Hits g D (below b i.val k)) (hr : Hits g D (above b i.val k)) :
    Hits g D b :=
  fun Y hy hx => (split hx i k).elim (hl Y hy) (hr Y hy)

#print axioms exclude
#print axioms hit_batch
end Thomson18.OrbitCover
