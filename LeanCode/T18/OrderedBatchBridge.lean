import T18.OrderedBatch
import T18.OrderedDynamic

/-! The signed 25-row and 30-row price tests both imply the same
real statement, using only the certified tables of the current bank. -/
namespace Thomson18.Ordered.Lite
noncomputable section
open CAP

def Valid (d : Bank) : Prop :=
  ∀ i, ∃ B, Leaf.ValidTable (d.words i) (Dynamic.line (d.lo i) (d.hi i)) B

def grid (d : Bank) (r : Record) : D6.Grid :=
  fun p => Dynamic.line (d.lo (tableId r p)) (d.hi (tableId r p))

variable {d : Bank} {r : Record}

theorem ends_ok (h : roots d r = true) (p : Pair) :
    d.lo (tableId r p) ≤ floorD (atCut r.a r.c p).2 ∧
    floorD (atCut r.a r.c p).1 + 1 ≤ d.hi (tableId r p) :=
  let q := Bool.and_eq_true_iff.mp (every_sound (Bool.and_eq_true_iff.mp h).1 p)
  ⟨Nat.le_sqrt.mpr (Nat.ble_eq.mp q.1),
    Nat.succ_le_of_lt (Nat.sqrt_lt.mpr (Nat.blt_eq.mp q.2))⟩

theorem fits {Y : Configuration} (h : roots d r = true) (hy : Admissible Y)
    (hc : Exceptional r.a r.c Y) :
    Tree.Contains (D6.realGrid (grid d r)) (Tree.chord Y) Tree.full :=
  fun p =>
    let x := d.lo (tableId r p)
    let y := d.hi (tableId r p)
    let u := atCut r.a r.c p
    have lo : (x : ℝ) ≤ floorD u.2 := Nat.cast_le.mpr (ends_ok h p).1
    have hi : (floorD u.1 : ℝ)+1 ≤ y := by exact_mod_cast (ends_ok h p).2
    have low : D6.realGrid (grid d r) p 0 ≤ gridPoint u 0 :=
      by
        norm_num [D6.realGrid, grid, Dynamic.line, Fast.knot_cast, gridPoint]
        linarith only [lo]
    have high : gridPoint u 32 ≤ D6.realGrid (grid d r) p 32 :=
      by
        norm_num [D6.realGrid, grid, Dynamic.line, Fast.knot_cast, gridPoint]
        linarith only [hi]
    ⟨low.trans (exceptional_chord hy hc p).1, (exceptional_chord hy hc p).2.trans high⟩

theorem prices {i : Nat} {b : Tree.Box} (tab : Valid d) (h : numeric d r i = true)
    (hb : Leaf.Encodes (r.job.pb i) b) : D6.Numeric (grid d r) b :=
  have tt : Leaf.Tables d.words r.job.types (grid d r) := fun p => tab (tableId r p)
  if e : r.original = true then
    Leaf.check_sound (w := r.job.w i) tt hb (by simpa only [numeric, if_pos e] using h)
  else
    have v : Leaf.Lite.check 540 d.words r.job.types (r.job.pb i) (r.job.w i) = true :=
      by simpa only [numeric, if_neg e] using h
    Leaf.Layout.thirty.check_sound (w := r.job.w i) (entries := 540) tt hb v

private theorem audit_eq : Leaf.Lite.audit = Leaf.Block.audit := rfl
private theorem initial_eq : Leaf.Lite.initial = Leaf.Block.initial := rfl

set_option maxHeartbeats 700000 in
theorem excluded (tab : Valid d) (h : Paid d r) : Excluded r.a r.c :=
  let p := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1).2
  have ha : Leaf.Block.audit r.job.pb r.n 96 r.n r.t Leaf.Block.initial 0 = true :=
    by rw [← audit_eq, ← initial_eq]; exact p.2
  have hl : Tree.Leaves (fun _ b => D6.Numeric (grid d r) b) 96 r.n r.t Tree.full 0 :=
    Leaf.Block.audit_sound (P := fun _ b => D6.Numeric (grid d r) b)
      (boxes := r.job.pb) (limit := r.n)
      (fun j hj _ hb => prices tab (h.2 j hj) hb) ha Leaf.Block.initial_ok
  fun _ hy hc =>
    let ⟨_,_,hn,hd⟩ := Tree.reach (P := fun _ b => D6.Numeric (grid d r) b) p.1 hl (fits h.1 hy hc)
    D6.numerical_sound hn hy hd

def key (r : Record) : Regrid.Key := (r.a,r.c)

theorem verified {xs : List Record} (tab : Valid d) (h : All d xs) :
    Regrid.Verified (xs.map key) :=
  fun _ hk =>
    let ⟨r,hr,he⟩ := List.mem_map.mp hk
    he ▸ (show Excluded (key r).1 (key r).2 from excluded tab (h r hr))

#print axioms verified
end
end Thomson18.Ordered.Lite
