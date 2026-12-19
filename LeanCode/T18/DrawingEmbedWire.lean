import T18.DrawingEmbedSwitch

/-!
A witness has 20 bits for the bank address and 153 bits for the nine
switches. Link positions are implicit in the triangular slot order.
-/
noncomputable section
open CAP CAP.Enum
open Thomson18.Queue (Vertex vertex edge allV_sound)
namespace Thomson18.Generation.Packed.Wire
open Switch (compare_sound)

structure LinkData where
  size : ℕ
  forward : ℕ
  backward : ℕ
  codes : ℕ

def LinkData.ring (d : LinkData) : Ring :=
  ⟨d.size, ⟨d.forward,d.backward⟩, []⟩

structure Item where
  key : Graph
  links : List LinkData

def address (s r : ℕ) :=
  Nat.add (Nat.div (Nat.mul (Nat.sub r 1) (Nat.sub r 2)) 2) s

def attempt (b : Bank) (q n : ℕ) (i : Vertex) (d : LinkData) (s r ticket : ℕ) :=
  match b.lookup (Nat.land 1048575 ticket) with
  | none => false
  | some t => Switch.compare q n i d.ring s r t (Nat.shiftRight ticket 20)

def choices (b : Bank) (q n : ℕ) (i : Vertex) (d : LinkData) :=
  cycles q n i d.ring && prefixOK d.ring &&
    allBelow (fun r => allBelow (fun s => !legal d.ring s r ||
      frcN (slot 173 d.codes (address s r)) (attempt b q n i d s r) ||
      !bounded q n i d.ring s r) (Nat.sub r 1)) d.size

def verify (b : Bank) (n : ℕ) (w : Item) :=
  layout w.key && allBelow (fun j =>
    match w.links[j]? with
    | none => false
    | some d => choices b w.key n (vertex j) d) n

variable {b : Bank} {q : Graph} {n : ℕ} {d : LinkData} {i : Vertex} {s r : ℕ}
variable {H : AdjTable} {w : Item}

theorem choice_sound (hb : b.good = true) (hl : b.layouts = true) (hn : n < 18)
    (hi : i.val < n) (hq : layout q = true) (h : choices b q n i d = true)
    (hs : s+2 ≤ r) (hr : r < d.ring.d) (hne : ¬ (s = 0 ∧ r+1 = d.ring.d))
    (hc : eligible n (newEdge q n i d.ring s r) = true) :
    ∃ g ∈ b.list, ∃ p : Equiv.Perm Vertex,
      ∀ u v, newEdge q n i d.ring s r u v = edge g (p u) (p v) := by
  obtain ⟨top,all⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨cy,pref⟩ := Bool.and_eq_true_iff.mp top
  have test := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp all r hr) s
    (by change s < r - 1; omega)
  have leg : legal d.ring s r = true := by simp [legal,Nat.ble_eq,hs];omega
  have ha : attempt b q n i d s r (slot 173 d.codes (address s r)) = true := by
    rw [eligibility hq hn hi cy pref hs hr,hc,leg] at test
    simp only [Bool.not_true,Bool.false_or,Bool.or_false] at test
    exact test
  unfold attempt at ha
  split at ha
  · contradiction
  · rename_i t ht
    have mem := List.mem_of_getElem? ((b.correct hb _).symm.trans ht)
    have data := (allList_iff _ _).mp (b.layouts_sound hl) _ mem
    exact ⟨t,mem,compare_sound hq data hn hi cy pref hs hr ha⟩

theorem verify_sound (hb : b.good = true) (hl : b.layouts = true) (hn : n < 18)
    (h : verify b n w = true)
    (split : ∀ q, Same (edge q) (edge w.key) → Prefix n q → SplitOf q n H)
    (fit : ∀ G, Same G H → eligible n G = true) : ∃ q ∈ b.list, Same (edge q) H := by
  obtain ⟨hq,ht⟩ := Bool.and_eq_true_iff.mp h
  have keys (i : Vertex) (hi : i.val < n) : ∃ d, choices b w.key n i d = true := by
    have e := (allBelow_iff _ _).mp ht i.val hi
    rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at e
    split at e
    · contradiction
    · exact ⟨_,e⟩
  have act : Prefix n w.key := by
    intro i hi
    obtain ⟨d,hd⟩ := keys _ hi
    have x := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hd).1).1
    simp only [cycles,Bool.and_eq_true,Nat.ble_eq] at x
    obtain ⟨⟨⟨⟨_,lo⟩,_⟩,adj⟩,_⟩ := x
    refine ⟨d.ring.order.fn 0,?_⟩
    rw [eq_of_beq (allV_sound adj 0),Nat.blt_eq]
    change 0 < d.ring.d
    omega
  obtain ⟨i,u,v,C,hi,cut,graphs⟩ := split w.key ⟨Equiv.refl _,fun _ _ => rfl⟩ act
  obtain ⟨d,hd⟩ := keys _ hi
  have hc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hd).1).1
  simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨hp,_⟩,hcard⟩,adj⟩,link⟩ := hc
  let R := d.ring
  let p := R.order.perm hp
  have e : Link (edge w.key) i R.d p := by
    refine ⟨hcard.trans hn,fun j => ?_,(allBelow_iff _ _).mp link⟩
    change edge _ _ (R.order.fn j) = true ↔ _
    rw [eq_of_beq (allV_sound adj j),Nat.blt_eq]
  obtain ⟨s,k,h₁,h₂,h₃,h₄⟩ := convert_cut (R := R) e (fun _ => rfl) cut graphs
  obtain ⟨t,mem,f,hf⟩ := choice_sound hb hl hn hi hq hd h₁ h₂ h₃ (fit _ h₄)
  obtain ⟨j,hj⟩ := h₄
  refine ⟨t,mem,f.symm.trans j,fun x y => ?_⟩
  simpa [Equiv.trans_apply] using
    (hf (f.symm x) (f.symm y)).symm.trans (hj (f.symm x) (f.symm y))

def Checked (b : Bank) (n : ℕ) (src : List Item) : Prop :=
  ∀ w ∈ src, verify b n w = true

theorem Checked.of_bool {src : List Item} (h : allList (verify b n) src = true) :
    Checked b n src := (allList_iff _ _).mp h

theorem Checked.concat {xs ys : List Item} (a : Checked b n xs) (c : Checked b n ys) :
    Checked b n (xs ++ ys) :=
  fun w hw => (List.mem_append.mp hw).elim (a w) (c w)

theorem Checked.cover {src : List Item} (h : Checked b n src)
    (lo : 6 ≤ n) (hi : n < 18) (good : b.good = true) (hl : b.layouts = true)
    (prev : Covers n (src.map fun w => plain w.key)) :
    Covers (n+1) (b.list.map plain) := by
  intro H e
  cases e with
  | start => omega
  | grow old split fit =>
    obtain ⟨g,hg,p,hp⟩ := prev _ old
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    have read (i j : Vertex) : edge r.key i j = _ :=
      (plain_edge r.key i j).symm.trans (hp i j)
    obtain ⟨t,mem,f,ef⟩ := verify_sound good hl hi (h r hr)
      (fun q ⟨j,hj⟩ => split q ⟨j.trans p,fun a b => (hj a b).trans (read _ _)⟩) fit
    exact ⟨plain t,List.mem_map.mpr ⟨t,mem,rfl⟩,f,
      fun i j => (plain_edge t i j).trans (ef i j)⟩

#print axioms Checked.cover
end Thomson18.Generation.Packed.Wire

