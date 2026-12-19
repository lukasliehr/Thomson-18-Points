import T18.DeleteForestTrial
import T18.PriceFast

/-!
A packed coarse price, without any strengthened sparse-contact flag.
One column may pay for many distinct intermediate or terminal graphs.
-/

noncomputable section
open CAP Finset Thomson18.Drawing
open Thomson18.Queue (Vertex vertex)
open Thomson18.PriceScan.Fast (sumN triangular bias bit_spec)
open Thomson18.PriceScan (count18)
namespace Thomson18.Deletion.Funded

def index (a i j : ℕ) :=
  Nat.add (Nat.add (count18 (Sweep.joint a i j))
      (Nat.mul 7 (Nat.sub (Nat.add (Strip.dv a i) (Strip.dv a j)) 8)))
    (Nat.mul 35 (PriceScan.Fast.bit a i j))

def points (w a : ℕ) :=
  sumN 18 fun j => sumN j fun i => slot 72 w (index a i j)

theorem lookup (g : Graph) (i j : Vertex) :
    index (Strip.unpack g) i.val j.val = coarse g i j :=
  have bit : PriceScan.Fast.bit (Strip.unpack g) i.val j.val =
      (if Queue.edge g i j then (1:ℕ) else 0) :=
    (bit_spec _ i j).trans (if_congr
      (iff_of_eq (congrArg (· = true) (Wires.unpacked g i j))) rfl rfl)
  by simp only [index,coarse,Prices.idx,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,
    Strip.degree_eq,Strip.common_eq,bit,Nat.mul_zero,Nat.add_zero]

theorem amount (c : Prices.Column) (g : Graph) :
    (points c.prices (Strip.unpack g) : ℤ) - 153*2^71 =
      Zonal.pairs (fun i j => Prices.weight c (coarse g i j)) :=
  let f := fun i j => slot 72 c.prices (index (Strip.unpack g) i j)
  have point (i j : Vertex) :
      ((if i < j then f i.val j.val else 0 : ℕ) : ℤ) - (if i < j then 2^71 else 0) =
        (if i < j then Prices.weight c (coarse g i j) else 0) :=
    if e : i < j then
      have exactSlot : (slot 72 c.prices (coarse g i j) : ℤ) - 2^71 =
          Prices.weight c (coarse g i j) := rfl
      by simpa only [f,if_pos e,lookup] using exactSlot
    else by simp only [if_neg e,Nat.cast_zero,sub_zero]
  have all := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => point i j
  have eq : ((sumN 18 fun j => sumN j fun i => f i j) : ℤ) - 153*2^71 =
      Zonal.pairs (fun i j => Prices.weight c (coarse g i j)) :=
    by simpa only [triangular f,← bias,Zonal.pairs,Nat.cast_sum,← sum_sub_distrib] using all
  eq

def price (column : Fin 9) (a : ℕ) :=
  let c := Prices.columns column
  decide (0 ≤ c.base + ((points c.prices a : ℤ) - 153*2^71))

theorem priced {g : Graph} {A : Atlas} {p : Equiv.Perm Vertex} {column : Fin 9}
    (read : Reads A g p) (h : price column (Strip.unpack g) = true) :
    Cover.Priced false A.edge :=
  let c := Prices.columns column
  have hv : 0 ≤ c.base + ((points c.prices (Strip.unpack g) : ℤ) - 153*2^71) :=
    of_decide_eq_true h
  ⟨column,hv.trans_eq ((congrArg (c.base + ·) (amount c g)).trans (read.score c))⟩

def node (column : Fin 9) (n a : ℕ) :=
  Nat.blt 6 (Forest.peak a 18) || Nat.blt 9 (n + Strip.fours a) || price column a

theorem terminal {g : Graph} {A : Atlas} {p : Equiv.Perm Vertex} {column : Fin 9} {n : ℕ}
    (read : Reads A g p) (env : A.Envelope 0)
    (bound : n + (univ.filter fun i => A.degree i = 4).card ≤ 9)
    (h : node column n (Strip.unpack g) = true) : Cover.Priced false A.edge :=
  have ⟨z,eq⟩ := Forest.attains (Strip.unpack g) 18
  have top := (eq.trans (Strip.degree_eq g z)).trans_le ((read.degree z).trans_le (env.1 _))
  have few := (congrArg (n + ·) ((Strip.fours_eq g).trans read.fours_eq)).trans_le bound
  have no : ¬(Nat.blt 6 (Forest.peak (Strip.unpack g) 18) ||
      Nat.blt 9 (n+Strip.fours (Strip.unpack g))) = true :=
    fun bad => (Bool.or_eq_true_iff.mp bad).elim
      (fun e => (Nat.blt_eq.mp e).not_ge top) (fun e => (Nat.blt_eq.mp e).not_ge few)
  priced (column := column) read ((Bool.or_eq_true_iff.mp h).resolve_left no)

#print axioms terminal
end Thomson18.Deletion.Funded
