import T18.LeafShort
import T18.PriceCount

/-! Faster preprocessing of individual ordinary tickets. Decompose
each common-neighbor count into two certified nine-bit lookups.
Only integer endpoint pairs are compared at the selected grid index. -/
namespace Thomson18.Leaf.Short.Fast
open CAP
noncomputable section
open _root_.Thomson18.Tree (edgeD nonedgeD commonD)

def adjacency (r : Record) (i j : Label) :=
  let e := Queue.adjacent r.adj i j
  let c := PriceScan.count r.adj i j
  (e == Queue.edge r.key i j) &&
    (Queue.adjacent r.thin i j == (e && Nat.ble c 1))

theorem adjacency_eq (r : Record) : adjacency r = adjTest r :=
  funext fun _ => funext fun _ => by simp only [adjacency,adjTest,PriceScan.count_eq]

def endpoints (r : Record) (i j : Label) : Nat × Nat :=
  let c := PriceScan.count r.adj i j
  if Queue.adjacent r.adj i j then (edgeD .strong c,715541752)
  else (commonD c,nonedgeD .strong c (PriceScan.count r.thin i j))

theorem endpoints_eq (r : Record) : endpoints r = floors r :=
  funext fun _ => funext fun _ => by simp only [endpoints,floors,PriceScan.count_eq]

/-- Two 32-bit endpoint slots for each table. -/
def bank : Nat := 0x6ced3f1a43f5b241354fe0372aa64cf8773594015b90ff1d6ebfcc9549001fa76d73ccda43f5b2416d73ccda42e7f2c042e7f2c12aa64cf83e838d912aa64cf8
def lo (i : Nat) := slot 32 bank (Nat.mul 2 i)
def hi (i : Nat) := slot 32 bank (Nat.add (Nat.mul 2 i) 1)

theorem catalog : ∀ i : Fin 8,
    Shared.cuts i 0 = 32 * (lo i : ℤ) ∧ Shared.cuts i 32 = 32 * (hi i : ℤ) :=
  by decide +kernel

def row (r : Record) (p : Ordered.Pair) :=
  let u := endpoints r (Ordered.ends p).1 (Ordered.ends p).2
  let v := slot 8 r.job.types p.val
  Nat.blt v 8 && Nat.beq (lo v) u.2 && Nat.beq (hi v) (Nat.add u.1 1)

theorem row_ok {r : Record} {p : Ordered.Pair} (h : row r p = true) : slotTest r p = true :=
  let v := slot 8 r.job.types p.val
  let z := Bool.and_eq_true_iff.mp h
  let x := Bool.and_eq_true_iff.mp z.1
  let hv : v < 8 := Nat.blt_eq.mp x.1
  let h0 := catalog ⟨v,hv⟩
  have h1 := Nat.beq_eq.mp x.2
  have h2 := Nat.beq_eq.mp z.2
  by
    simp only [slotTest,Bool.and_eq_true,decide_eq_true_eq,← endpoints_eq r]
    exact ⟨h0.1.trans (congrArg (fun n : Nat => (32:ℤ)*(n:ℤ)) h1),
      h0.2.trans (by rw [h2, Nat.add_eq, Nat.cast_add,Nat.cast_one])⟩

def readyB (r : Record) :=
  Queue.allPairs (adjacency r) && Ordered.every (row r) &&
    Block.audit r.job.pb r.n 96 r.n r.t Block.initial 0

theorem ready_ok {r : Record} (h : readyB r = true) : ready r = true :=
  let z := Bool.and_eq_true_iff.mp h
  let x := Bool.and_eq_true_iff.mp z.1
  let a : Queue.allPairs (adjTest r) = true := (adjacency_eq r) ▸ x.1
  let b : Ordered.every (slotTest r) = true :=
    (CAP.Enum.allBelow_iff _ _).mpr fun i _ => row_ok (Ordered.every_sound x.2 (Ordered.pair i))
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,z.2⟩

end
end Thomson18.Leaf.Short.Fast

