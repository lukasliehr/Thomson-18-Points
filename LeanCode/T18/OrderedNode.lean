import T18.OrderedMotion

/-! Recursive soundness of the compact tree format. The preserved order
is part of the leaf domain. This permits a certificate to use any valid
outward rounding of the order intersection at a leaf. -/
namespace Thomson18.Ordered.Replay
noncomputable section

abbrev Price := Nat → Box → Prop

def Leaves (m : Move) (P : Price) : Nat → Nat → Nat → Box → Nat → Prop
  | 0, _, _, _, _ => False
  | d+1, n, t, b, base =>
    if Nat.beq n 1 then P base b else
      Leaves m P d (size t) (left t) (child m t false b) base ∧
      Leaves m P d (Nat.sub n (size t)) (right t) (child m t true b) (base + size t)

def Prices (m : Move) (P : Price) : Node → Box → Nat → Prop
  | .atom n t, b, base => Leaves m P 96 n t b base
  | .fork i k l r, b, base =>
    Prices m P l (Tree.below b i k) base ∧
    Prices m P r (Tree.above b i k) (base + l.leaves)

def Leaf (g : Tree.Grid) (o : Tree.Order) : Price :=
  fun _ b => ∀ Y : Configuration, Admissible Y → Tree.InOrder o Y →
    Tree.Contains g (Tree.chord Y) b → U < energy Y

variable {a : Stage} {c : Cut} {P : Price}

theorem legal_axis {i k : Nat} {b : Box} (h : interior i k b = true) :
    i < 153 := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1

def Reaches (a : Stage) (c : Cut) (P : Price) (b : Box) : Prop :=
  ∀ Y, Tree.Possible (grid a c) (order a c) b Y →
    ∃ n u Z, P n u ∧ Tree.Possible (grid a c) (order a c) u Z

theorem reach_atom (ha : valid a = true) :
    ∀ (d : Nat) {n t : Nat} {b : Box} {base : Nat},
      shape a.move (a.partner c == c.p) d n t b = true →
      Leaves a.move P d n t b base → Reaches a c P b
  | 0, _, _, _, _, _, hp => False.elim hp
  | d+1, n, t, b, base, hs, hp =>
    if e : Nat.beq n 1 = true then
      fun Y hy => ⟨base,b,Y,by simpa only [Leaves, if_pos e] using hp,hy⟩
    else
      have hh :
          (interior (axis t) (index t) b = true ∧
            allowed a.move (a.partner c == c.p) t b = true) ∧
          (Nat.blt 0 (size t) = true ∧ Nat.blt (size t) n = true) ∧
          shape a.move (a.partner c == c.p) d (size t) (left t) (child a.move t false b) = true ∧
          shape a.move (a.partner c == c.p) d (Nat.sub n (size t)) (right t) (child a.move t true b) = true :=
        by simpa only [shape, if_neg e, Bool.and_eq_true] using hs
      have hc :
          Leaves a.move P d (size t) (left t) (child a.move t false b) base ∧
          Leaves a.move P d (Nat.sub n (size t)) (right t) (child a.move t true b) (base+size t) :=
        by simpa only [Leaves, if_neg e] using hp
      fun Y hy =>
        let ⟨s,Z,hz⟩ := progress ha (legal_axis hh.1.1) hh.1.2 hy
        match s, hz with
        | false, hz' => reach_atom ha d hh.2.2.1 hc.1 Z hz'
        | true, hz' => reach_atom ha d hh.2.2.2 hc.2 Z hz'

theorem reach_node (ha : valid a = true) :
    ∀ (tree : Node) {b : Box} {base : Nat},
      replay a.move (a.partner c == c.p) tree b = true →
      Prices a.move P tree b base → Reaches a c P b
  | .atom n t, _, _, hs, hp => reach_atom ha 96 hs hp
  | .fork i k l r, b, base, hs, hp =>
    have hh : interior i k b = true ∧
        replay a.move (a.partner c == c.p) l (Tree.below b i k) = true ∧
        replay a.move (a.partner c == c.p) r (Tree.above b i k) = true :=
      by simpa only [replay, Bool.and_eq_true] using hs
    have hc : Prices a.move P l (Tree.below b i k) base ∧
        Prices a.move P r (Tree.above b i k) (base+l.leaves) := hp
    fun Y hy =>
      (Tree.split hy.2.2 ⟨i,legal_axis hh.1⟩ k).elim
        (fun h => reach_node ha l hh.2.1 hc.1 Y ⟨hy.1,hy.2.1,h⟩)
        (fun h => reach_node ha r hh.2.2 hc.2 Y ⟨hy.1,hy.2.1,h⟩)

def Priced (j : Job) :=
  Prices j.a.move (Leaf (grid j.a j.c) (order j.a j.c)) j.tree Tree.full 0

theorem exclusion {j : Job} (ha : valid j.a = true) (hv : fits j = true) (hp : Priced j) :
    Excluded j.a j.c :=
  fun Y hy hx => lt_of_not_ge fun he =>
    have hh : Tree.Possible (grid j.a j.c) (order j.a j.c) Tree.full Y :=
      ⟨⟨hy, he⟩, exceptional_order hy hx, exceptional_chord hy hx⟩
    let ⟨_,_,Z,hleaf,hz⟩ := reach_node (c := j.c) (base := 0)
      (P := Leaf (grid j.a j.c) (order j.a j.c)) ha j.tree hv hp Y hh
    hz.1.2.not_gt (hleaf Z hz.1.1 hz.2.1 hz.2.2)

end
end Thomson18.Ordered.Replay

