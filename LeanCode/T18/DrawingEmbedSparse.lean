import T18.DrawingEmbedThrough16
import T18.DrawingEmbedTiny
import T18.DrawingEmbedFastChoice
import T18.DrawingEmbedMasks
import T18.DrawingEmbedPilot
import T18.DrawingEmbedOrders

/-!
The preferred-contraction checker uses two layouts. A link can supply one
shared projection, or 21 bits per cut and an additional 67 bits for each
explicit image match. The classifier and the packed index are untrusted.
Each selected alternative is checked against the actual graph and cut.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
open CAP CAP.Enum
open Thomson18.Queue (Vertex vertex edge applyCode)
open Thomson18.Drawing Finset
open Thomson18.Generation.Packed
open Thomson18.Generation.Packed.Wire (Item LinkData address)
open scoped Classical
namespace Thomson18.Generation.Priority.Sparse

def total (d : LinkData) := Nat.div (Nat.mul (Nat.sub d.size 1) (Nat.sub d.size 2)) 2

def ranks (bits : ℕ) :=
  Nat.add (Nat.add (population bits) (population (Nat.shiftRight bits 18)))
    (Nat.add (Nat.add (population (Nat.shiftRight bits 36)) (population (Nat.shiftRight bits 54)))
        (Nat.add (population (Nat.shiftRight bits 72)) (population (Nat.shiftRight bits 90))))

def baseWord (d : LinkData) (j : ℕ) :=
  slot 20 (Nat.shiftRight d.codes (total d)) j

def imageWord (d : LinkData) (j : ℕ) :=
  let extra := Nat.shiftRight d.codes (Nat.mul 21 (total d))
  let rank := ranks (Nat.land d.codes (mask j))
  Nat.lor (baseWord d j) (Nat.shiftLeft (slot 67 extra rank) 20)

def testCase (b : Bank) (q n : ℕ) (i : Vertex) (d : LinkData) (s r : ℕ) :=
  if Nat.beq (bit d.codes (address s r)) 1 then
    frcN (imageWord d (address s r)) (Tiny.attempt Tiny.broad b q n i d s r)
  else Fast.masked q n i d.ring s r (baseWord d (address s r)) ||
    reject false (newEdge q n i d.ring s r) i (vertex n) (baseWord d (address s r))

def choices (b : Bank) (q n : ℕ) (i : Vertex) (d : LinkData) :=
  Fuse.checkLink q n i d.ring &&
    allBelow (fun r => allBelow (fun s => !legal d.ring s r ||
      testCase b q n i d s r || !bounded q n i d.ring s r) (Nat.sub r 1)) d.size

variable {b : Bank} {q : Graph} {n : ℕ} {d : LinkData} {i : Vertex} {s r : ℕ}
variable {G H : AdjTable} {u v a : Vertex}

theorem choice_sound (hb : b.good = true) (hl : b.layouts = true) (hn : n < 18)
    (hi : i.val < n) (hq : layout q = true) (h : choices b q n i d = true)
    (hs : s+2 ≤ r) (hr : r < d.ring.d) (hne : ¬ (s = 0 ∧ r+1 = d.ring.d))
    (hc : eligible n (newEdge q n i d.ring s r) = true)
    (hk : Keeps false i n (newEdge q n i d.ring s r) H) :
    ∃ g ∈ b.list, ∃ p : Equiv.Perm Vertex,
      ∀ u v, newEdge q n i d.ring s r u v = edge g (p u) (p v) := by
  obtain ⟨top,all⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨cy,pref⟩ := Fuse.links_ok hn hq top
  have test := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp all r hr) s
    (by change s < r - 1; omega)
  have leg : legal d.ring s r = true := by simp [legal,Nat.ble_eq,hs];omega
  have ok : testCase b q n i d s r = true := by
    rw [eligibility hq hn hi cy pref hs hr,hc,leg] at test
    simp only [Bool.not_true,Bool.false_or,Bool.or_false] at test
    exact test
  have ha : Tiny.attempt Tiny.broad b q n i d s r (imageWord d (address s r)) = true := by
    unfold testCase at ok
    split at ok
    · exact ok
    · exact (must_keep hk _ ((Bool.or_eq_true_iff.mp ok).elim
        (Fast.masked_ok hq hn hi cy pref hs hr) id)).elim
  unfold Tiny.attempt at ha
  split at ha
  · contradiction
  · rename_i t ht
    have mem := List.mem_of_getElem? ((b.correct hb _).symm.trans ht)
    have data := (allList_iff _ _).mp (b.layouts_sound hl) _ mem
    exact ⟨t,mem,Tiny.compare_sound hq data hn hi cy pref hs hr ha⟩

def cards (d : LinkData) :=
  (List.range (Nat.land 31 d.backward)).map fun j => applyCode d.forward (vertex j)

def check (q n : ℕ) (entries : List LinkData) (out : Bank) :=
  allBelow (fun i =>
    Nat.blt 0 (degree (edge q) (vertex i)) &&
    match entries[i]? with
    | none => false
    | some d => if Nat.beq d.size 0 then Projection.shared (edge q) (vertex i) (cards d)
      else choices out q n (vertex i) d) n

variable {entries : List LinkData} {out : Bank}


variable {β : Vertex}

theorem active (ok : check q n entries out = true) : Prefix n q :=
  fun i hi =>
    have h := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp ok i.val hi)).1
    have eq : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have ⟨j,hj⟩ := card_pos.mp (by simpa only [degree_eq,eq] using h :
      0 < (hood (edge q) i).card)
    ⟨j,hood_mem.mp hj⟩

theorem pivot (ok : check q n entries out = true) (m : Mesh H)
    (h : Contractible H u v a β) (best : Best false H u v)
    (hn : n < 18) (size : (support (merge H u v)).card = n)
    (e : Same (edge q) (merge H u v)) :
    ∃ (i : Vertex) (d : LinkData) (x y : Vertex) (C : Vertex → Bool),
      i.val < n ∧ choices out q n i d = true ∧ ActiveCut (edge q) i x y C ∧
      ∀ k, Keeps false i n (detached (edge q) n i x y C k) H := by
  have hq := active ok

  obtain ⟨p,fresh,ep⟩ := hq.rename hn e size h.merged_sym Contractible.merged_deleted
  have c := h.rename p
  have t : Thomson18.Queue.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have hl : (p.symm u).val < n := by
    rw [← hq.positions hn size ep, p.apply_symm_apply]
    exact mem_support.mpr ⟨a,h.mark_a⟩
  have opt : ∃ d, choices out q n (p.symm u) d = true := by
    have v₁ := (Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp ok _ hl)).2
    rw [show vertex (p.symm u).val = p.symm u from Fin.ext (Nat.mod_eq_of_lt (p.symm u).isLt)] at v₁
    split at v₁
    · contradiction
    · rename_i d he
      split at v₁
      · exact (Projection.impossible m h best ep v₁).elim
      · exact ⟨d,v₁⟩
  obtain ⟨d,hd⟩ := opt
  refine ⟨p.symm u,d,p.symm a,p.symm β,(pull H p) (p.symm v),hl,hd,?_,fun k => ?_⟩
  · rw [t]; exact c.active
  · rw [t]
    let w := (exchange (p.symm u) (p.symm v) k).trans p
    have ec (i j : Vertex) : detached (merge (pull H p) (p.symm u) (p.symm v))
        n (p.symm u) (p.symm a) (p.symm β) (pull H p (p.symm v)) k i j = H (w i) (w j) :=
      c.expand_exact hv k i j
    have hv' : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    refine ⟨⟨w,ec⟩,?_⟩
    cases k
    · exact Or.inr (transport ec (by simpa [w,exchange,← hv'] using best))
    · exact Or.inl (transport ec (by simpa [w,exchange,← hv'] using best))

theorem split (hb : out.good = true) (hlay : out.layouts = true) (hq : layout q = true)
    (ok : check q n entries out = true) (m : Mesh H)
    (h : Contractible H u v a β) (best : Best false H u v)
    (hn : n < 18) (size : (support (merge H u v)).card = n)
    (e : Same (edge q) (merge H u v))
    (fit : ∀ K, Same K H → eligible n K = true) :
    ∃ g ∈ out.list, Same (edge g) H := by
  obtain ⟨i,d,u,v,C,hi,t,c,graphs⟩ := pivot ok m h best hn size e
  let R := d.ring
  have hc : cycles q n i R = true := (Fuse.links_ok hn hq (Bool.and_eq_true_iff.mp t).1).1
  simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨hp,_⟩,hcard⟩,adj⟩,link⟩ := hc
  let p := R.order.perm hp
  have hl : Link (edge q) i R.d p := by
    refine ⟨hcard.trans hn,fun j => ?_,(allBelow_iff _ _).mp link⟩
    change edge _ _ (R.order.fn j) = true ↔ _
    rw [eq_of_beq (Thomson18.Queue.allV_sound adj j),Nat.blt_eq]
  obtain ⟨s,r,h₁,h₂,h₃,h₄⟩ := convert_cut (R := R) hl (fun _ => rfl) c graphs
  obtain ⟨g,hg,f,hf⟩ := choice_sound hb hlay hn hi hq t h₁ h₂ h₃ (fit _ h₄.1) h₄
  obtain ⟨j,hj⟩ := h₄.1
  refine ⟨g,hg,f.symm.trans j,fun x y => ?_⟩
  simpa [Equiv.trans_apply] using
    (hf (f.symm x) (f.symm y)).symm.trans (hj (f.symm x) (f.symm y))



def verify (b : Bank) (n : ℕ) (r : Item) :=
  Unpack.valid r.key && check r.key n r.links b

def Checked (b : Bank) (n : ℕ) (src : List Item) : Prop :=
  ∀ w ∈ src, verify b n w = true

theorem Checked.of_bool {src : List Item} (h : allList (verify b n) src = true) :
    Checked b n src := (allList_iff _ _).mp h

theorem Checked.concat {xs ys : List Item} (a : Checked b n xs) (c : Checked b n ys) :
    Checked b n (xs ++ ys) :=
  fun w hw => (List.mem_append.mp hw).elim (a w) (c w)

theorem Checked.advance {src : List Item} (h : Checked b n src)
    (lo : 6 ≤ n) (hi : n < 18) (good : b.good = true) (layouts : b.layouts = true)
    (prev : Reached n (src.map fun w => plain w.key)) :
    Reached (n+1) (b.list.map plain) :=
  fun G m hc hs hn hw fit => by
    obtain ⟨u,v,a,z,c,best⟩ := choose_edge false m hc hs (by omega) hw
    have hv : v ∈ support G := mem_support.mpr ⟨_,m.rev c.edge⟩
    have size : (support (merge G u v)).card = n := by
      rw [c.merge_support,card_erase_of_mem hv,hn];omega
    have limits : ∀ H, Same H (merge G u v) → eligible (n-1) H = true :=
      fun _ _ => by simp [eligible,Nat.beq_eq,show n-1 ≠ 17 by omega]
    obtain ⟨q,hq,p,ep⟩ := prev _ (c.merge_mesh m) (c.merge_conn hc) (c.merge_separates m hs)
      size (c.weight hw) limits
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hq
    obtain ⟨vld,checks⟩ := Bool.and_eq_true_iff.mp (h _ hw)
    have read : Same (edge w.key) (merge G u v) :=
      ⟨p,fun i j => (plain_edge w.key i j).symm.trans (ep i j)⟩
    obtain ⟨t,ht,f,hf⟩ := split good layouts (Unpack.sound vld) checks m c best hi size read fit
    exact ⟨plain t,List.mem_map.mpr ⟨t,ht,rfl⟩,f,fun i j => (plain_edge t i j).trans (hf i j)⟩

/-- Each batch gives a verified output bank and covers the full address
interval of its predecessor. -/
def Stage (n : ℕ) (prior next : Bank) : Prop :=
  ∃ rows, Through15.Window prior 0 prior.count rows ∧ Checked next n rows ∧
    next.good = true ∧ next.layouts = true

private theorem indexed {g : Graph} {xs : List Graph} (h : g ∈ xs) :
    ∃ j : ℕ, j < xs.length ∧ xs[j]? = some g := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp h with t|t
    · subst a
      exact ⟨0,Nat.succ_pos _,rfl⟩
    · obtain ⟨j,hj,e⟩ := ih t
      exact ⟨j+1,Nat.succ_lt_succ hj,e⟩

theorem Stage.advance {prior next : Bank} (h : Stage n prior next)
    (lo : 6 ≤ n) (hi : n < 18) (ok : prior.good = true)
    (prev : Reached n (prior.list.map plain)) :
    next.good = true ∧ Reached (n+1) (next.list.map plain) := by
  obtain ⟨rows,aligned,cert,good,layouts⟩ := h
  refine ⟨good,cert.advance lo hi good layouts ?_⟩
  intro G m conn sep size weight fit
  obtain ⟨q,hq,p⟩ := prev G m conn sep size weight fit
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hq
  obtain ⟨j,hj,e⟩ := indexed hg
  rw [Bank.length] at hj
  obtain ⟨w,hw,ew⟩ := aligned j (Nat.zero_le _) hj g ((prior.correct ok j).trans e)
  exact ⟨plain g,List.mem_map.mpr ⟨w,hw,ew⟩,p⟩

def Tail (roots : List Graph) : Prop :=
  ∃ mid last : Bank, Stage 16 Through16.dictionary mid ∧ Stage 17 mid last ∧
    last.list.map plain = roots

theorem generate {roots : List Graph} (h : Tail roots) : Reached 18 roots := by
  obtain ⟨mid,last,fst,snd,rfl⟩ := h
  obtain ⟨ok,first⟩ := fst.advance (by decide) (by decide) Through16.valid Through16.reached
  exact (snd.advance (by decide) (by decide) ok first).2

#print axioms generate
#print axioms Checked.advance
end Thomson18.Generation.Priority.Sparse


namespace Thomson18.Generation.Priority.Sparse.Example
open Thomson18.Generation.Packed
open Thomson18.Generation.Packed.Wire (Item)
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false
set_option profiler.threshold 20

noncomputable def rows7 : List Item := [⟨0x1d0003c004e001cc0073000f0006c79fd70000000000000000000000000000000000,[⟨4,0x1b0002c00090000400002307b9ac5a9283902030ca2,0x2307b9ac5a92838c26100a4,0x80000000005⟩,
    ⟨4,0xf0001c00050000400002307b9ac5a9283982028c82,0x2307b9ac5a92839861100a4,0xc000000030101c00100000000100030000080000000005⟩,
    ⟨5,0x73000cc002300084000100002307b9ac5a92838c46204a0,0x2307b9ac5a9283902331440,0x8000000000000002000001304a40100⟩,
    ⟨5,0x73000cc002300084000100002307b9ac5a92838c46204a0,0x2307b9ac5a9283902331440,0x8000000000000002000001304a40100⟩,
    ⟨4,0x138004600018000200002307b9ac5a9283948019841,0x2307b9ac5a928388c518404,0xc0000000000810080800000000060303000000000000000d⟩,
    ⟨4,0x3c000700014000100002307b9ac5a928398a418440,0x2307b9ac5a928398a418440,0x20000000000000060383000000000000000d⟩,
    ⟨4,0x74001500014000100002307b9ac5a928398a119040,0x2307b9ac5a928398a218480,0xc0000000000810080c08000000070580000000000000000d⟩]⟩]
noncomputable def row17 : Item := ⟨0xf80053601a0c0541012870650608b080143086843051870a20414c182903854038b00394003ef6728b1213088630438408206080d9001f00000,[⟨5,0x3e00078000e00018000200002307b9ac5a9283980520c41,0x2307b9ac5a9283988310405,0xd0340d034000000d034000000d0342⟩,
    ⟨0,425,2,0⟩,
    ⟨0,13,1,0⟩,
    ⟨0,13,1,0⟩,
    ⟨0,425,2,0⟩,
    ⟨5,0x10530410c00430000c000100002307b9ab5250728c4461820,0x2307b9a362d49408e431420,0x902400004000000902409024090250⟩,
    ⟨0,9,1,0⟩,
    ⟨0,9,1,0⟩,
    ⟨5,0x868421210808400210000400002307358b418a41840953ce2,0x23013dcd60c8b0a928380c5,0x12d0340d034000000d034084a00d0340⟩,
    ⟨4,0x1430040c00030000400002307b9ac5a4e62902042862,0x2307b9ac589434a0e6080a4,0x180000000015⟩,
    ⟨5,0x8b0820c20030800820000800002307358a398a41040b7a123,0x2301bdcd230225a92801cc5,0xd0340d034000012d0340d0352d0340⟩,
    ⟨0,9,1,0⟩,
    ⟨0,9,1,0⟩,
    ⟨4,0x541011040041000040000022f6ad4941ca41882074186,0x22280de17358b50128398a4,0x280000000025⟩,
    ⟨5,0x1a0c06030080c0003000040000022e62d49414831040d83ce6,0x2231408f7358b0814941cc5,0x1a9024090240000009024096a4090240⟩,
    ⟨0,9,1,0⟩,
    ⟨5,0xf8001e0003800060000800000023052507314831040f7358b,0x23020c4103dcd62d4941cc5,0x1a90240902400001a902409024090240⟩]⟩
noncomputable def targets : Bank := (.branch 3 (.branch 1 (.leaf 0x7cf80053601a0c0541012870650608b080143086843051870a20414e182983852038a803960032a6728b1213088630438408206080d9001ff8000) (.branch 1 (.leaf 0x41c8f80053601a0c0541032850650608b080143086843051a70828004e182903854038b80394003ef672831213088630428408206080d9001f4e080) (.leaf 0x1830f80053601a0c0541012870650628b088141086843051870a20414c182983056038b00394003ef6728b1212088630438408206080d9001f30600))) (.branch 1 (.leaf 0x1c20f80053601a0c05410128706506289088043286843051870a20414c182983854038b00394003ef6728b1213088430438408206080d9001f10e00) (.branch 1 (.leaf 0x4c102f80053601a0c0d01030870650608b080143086843051a70a20414c182903854038b00394003ef6728b1213088630438408006080d9001f020c8) (.leaf 0x5c002d80053603a0c0941032870650608b080143086843051870a20414c182903854038b00394003ef6728b1213088630438408206080d9001b000e8))))

theorem input : rows7.map (fun w => plain w.key) = Primer.output6 := by decide +kernel

theorem checked7 : Checked Packed.Pilot.out 7 rows7 :=
  Checked.of_bool (by decide +kernel)

theorem recovered : Reached 8 Primer.output7 :=
  have orig := (start_covers Primer.baseChecked).extend (by decide) Primer.checked6
  have prev : Reached 7 Primer.output6 := Orders.reached_of_cover (by decide) (by decide) orig
  Packed.Pilot.output_eq ▸ checked7.advance (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (input.symm ▸ prev)

set_option profiler true in
#count_heartbeats in
theorem checked17 : Checked targets 17 [row17] :=
  Checked.of_bool (by decide +kernel)

theorem replies {H : AdjTable} {u v a β : Vertex}
    (m : Mesh H) (h : Contractible H u v a β) (best : Best false H u v)
    (size : (support (merge H u v)).card = 17)
    (e : Same (edge row17.key) (merge H u v))
    (fit : ∀ K, Same K H → eligible 17 K = true) :
    ∃ g ∈ targets.list, Same (edge g) H :=
  have ok := Bool.and_eq_true_iff.mp (checked17 row17 (by simp))
  split (by decide +kernel) (by decide +kernel) (Unpack.sound ok.1) ok.2 m h best (by decide) size e fit

#print axioms recovered
#print axioms replies
end Thomson18.Generation.Priority.Sparse.Example
