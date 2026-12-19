import T18.StrongPriceKernel
import T18.OrbitIndex
import T18.LeafLiteBridge

/-! Import the large geometry once, after numerical subtrees have been checked. -/
noncomputable section
namespace Thomson18.StrongPrice
open _root_.Thomson18.Tree CAP Leaf OrbitCover
set_option maxHeartbeats 520000
set_option Elab.async false

def header (s : Spec) : Leaf.Run.Job := ⟨s.types,fun _ => 0,fun _ => 0⟩
def region (s : Spec) (b : Box) := ∃ i, i < s.countSkipped ∧ Encodes (s.boxes i) b
def grid (s : Spec) := OrbitCover.runs (header s)
def Good (s : Spec) (x : ℕ) := ∀ b : Box, Encodes x b → Hits (grid s) (region s) b

theorem check_identical : Lite.check 540 Lite.cat = Layout.thirty.check 540 Shared.cat := rfl

theorem terminal_sound {s : Spec} {x w : ℕ} (h : terminal s x w = true) : Good s x := by
  intro b hb Y hl hy
  by_cases hw : Nat.blt w s.countSkipped = true
  · simp only [terminal,hw,if_true,Nat.beq_eq] at h
    exact ⟨b,⟨w,Nat.blt_eq.mp hw,h.symm ▸ hb⟩,hy⟩
  · simp only [terminal,hw,Bool.false_eq_true,if_false,check_identical] at h
    have hn : Ordered.D6.Numeric (Leaf.Run.selected (header s)) b :=
      Layout.thirty.check_sound (entries := 540) (cat := Shared.cat) (types := s.types)
        (pb := x) (w := w) (g := Leaf.Run.selected (header s))
        (fun p => Shared.cells (slot 8 s.types p.val)) hb h
    exact False.elim (hl.2.not_gt (Ordered.D6.numerical_sound hn hl.1 hy.1))

theorem combine {s : Spec} {x i k : ℕ} (h : legal i k = true)
    (l : Good s (Lite.left x i k)) (r : Good s (Lite.right x i k)) : Good s x :=
  let hh := Bool.and_eq_true_iff.mp h
  have hk : k < 2^6 := Nat.blt_eq.mp hh.2
  fun _ hx => hit_fork ⟨i,Nat.blt_eq.mp hh.1⟩ k
    (l _ (Block.lower hx i k hk)) (r _ (Block.upper hx i k hk))

theorem forceB (x : ℕ) (f : ℕ → Bool) : frcN x f = f x := rfl

theorem scan_sound {s : Spec} {data d n t x j : ℕ}
    (h : scan s data d n t x j = true) : Good s x := by
  induction d generalizing n t x j
  · exact nomatch h
  case succ d ih =>
    by_cases e : Nat.beq n 1 = true
    · simp only [scan,if_pos e] at h
      exact terminal_sound h
    · simp only [scan,if_neg e,Bool.and_eq_true,forceB] at h
      exact combine h.1 (ih h.2.1) (ih h.2.2)

theorem sound {s : Spec} {x : ℕ} (h : Paid s x) : Good s x := by
  induction h with
  | group h => exact scan_sound h
  | fork h _ _ l r => exact combine h l r

def plain (types : Nat) : Spec := ⟨types,0,fun _ => 0⟩

theorem plain_resolves {types : ℕ} {r : Queue.Row}
    (hr : r ∈ Queue.records)
    (hg : Ordered.every (Leaf.Run.test (header (plain types)) r) = true)
    (h : Paid (plain types) Lite.initial) : Resolves r.graph := by
  intro y hy he X ha hx
  have hn : (Queue.records.map Queue.Row.graph).Nodup :=
    Queue.partition.1.symm ▸ Queue.partition.2.2.1
  have eq : y = r := List.inj_on_of_nodup_map hn hy hr he
  subst y
  have hf := Strong.to_full hr ha hx
  rw [← Strong.grid_eq hr] at hf
  have hx' : Contains (grid (plain types)) (chord (X ∘ (Queue.perm hr).symm)) full :=
    fun p => by
      have h0 := Leaf.Run.grid hr hg p 0 (by decide)
      have h1 := Leaf.Run.grid hr hg p 32 (by decide)
      simpa only [grid,runs,Ordered.D6.realGrid,full,h0,h1] using hf p
  by_contra! he
  obtain ⟨_,⟨j,hj,_⟩,_⟩ :=
    sound h full Block.initial_ok _ (low_perm ⟨ha,he⟩ (Queue.perm hr).symm) (root hx')
  exact Nat.not_lt_zero j hj

def orbitSpec (c : Certificate) : Spec :=
  ⟨c.job.types,c.skipped.size,c.skipped.box⟩

theorem orbit_resolves {c : Certificate} {r : Queue.Row}
    (hr : r ∈ Queue.records)
    (hg : Ordered.every (Leaf.Run.test c.job r) = true)
    (hs : stable c.job c.action = true) (ha : covers c.job c.action c.skipped = true)
    (h : Paid (orbitSpec c) Lite.initial) : Resolves r.graph :=
  exclude_row hr hg hs ha (sound h full Block.initial_ok)

#print axioms sound
#print axioms plain_resolves
#print axioms orbit_resolves
end Thomson18.StrongPrice
