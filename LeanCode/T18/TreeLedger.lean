import T18.TreeArchive
import T18.TreeRoots

/-! The first pass removes each target exactly once. A merge of complete
graph words checks the cover in linear time. The 70 survivors are compared
with Queue.queue in its original order up to permutation. -/
namespace Thomson18.Tree
noncomputable section

def takeQueue (j : Nat) (next : List Nat → Bool) : List Nat → Bool
  | [] => false
  | q :: qs => Nat.beq j q && next qs

def mergeCheck : List Nat → List Nat → List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → Bool)
    (fun xs ys => xs.isEmpty && ys.isEmpty)
    (fun j _ f xs ys =>
      match xs with
      | [] => takeQueue j (f []) ys
      | k :: ks => if Nat.beq j k then f ks ys else takeQueue j (f xs) ys)

theorem queue_step {j : Nat} {xs ys zs : List Nat} {f : List Nat → Bool}
    (h : takeQueue j f zs = true)
    (ih : ∀ l, f l = true → xs.Perm (ys ++ l)) :
    (j :: xs).Perm (ys ++ zs) := by
  cases zs
  · exact nomatch h
  case cons q qs =>
    have e : Nat.beq j q = true ∧ f qs = true := Bool.and_eq_true_iff.mp h
    exact (Nat.eq_of_beq_eq_true e.1).symm ▸
      ((ih qs e.2).cons q).trans List.perm_middle.symm

theorem merge_sound {xs ys zs : List Nat} (h : mergeCheck xs ys zs = true) :
    xs.Perm (ys ++ zs) := by
  induction xs generalizing ys zs
  case nil => cases ys <;> cases zs <;> first | exact .nil | exact nomatch h
  case cons j xs ih =>
    cases ys
    case nil =>
      exact queue_step (f := mergeCheck xs []) h (fun _ => ih)
    case cons k ys =>
      by_cases h' : Nat.beq j k = true
      · exact (Nat.eq_of_beq_eq_true h').symm ▸
          (ih (ys := ys) (zs := zs) (by simpa only [mergeCheck, if_pos h'] using h)).cons k
      · exact queue_step (f := mergeCheck xs (k :: ys))
          (by simpa only [mergeCheck, if_neg h'] using h) (fun _ => ih)

def remaining : List Nat := [
  0xd2528b1213088230430418204081c100e3003e8,
  0xd3528b1213088230430418204081c100e3003e8,
  0xd6728a1612098230430418206080a10071000f8,
  0xd6728a1612198230430418206080a10071001f8,
  0xd6728a1612198230430418206080b10031001e8,
  0xd6728a1613088210438408202080e10063003e8,
  0xd6728a1613088210438408206080e10063003e8,
  0xd6728a16130882304304182060809101e1003f0,
  0xd6728a161308c01841840c202080e10063003e8,
  0xd6728b021308c2184184082070804300e1001d8,
  0xd6728b021308c2184184082070804300e1003d8,
  0xd6728b021308c218418408207080630061003d8,
  0xf2728b1213088230420418207000510039000f8,
  0xf2728b1213088230430418204181c100a3003a8,
  0xf2728b121308c0104184086060804300e100358,
  0xf2728b121308c01041840c001080710033001e8,
  0xf2728b121308c01041840c003080710033001e8,
  0xf2728b121308c21041840c001080710033001e8,
  0xf2728b121308c21041840c003080710033001e8,
  0xf6328b1213088230420c30204181c100e1002b8,
  0xf6328b1213088230430008207080710027003c8,
  0xf6328b121308c01043040820708061007100178,
  0xf6328b121308c010430408207080610071001d8,
  0xf6328b121308c01043040860708061007100178,
  0xf6328b121308c01043041820708061007100178,
  0xf6328b121308c01043840820308061007100178,
  0xf6328b121308c010438408203080610071001f8,
  0xf6328b121308c01043840820708061007100178,
  0xf6328b121308c010438408207080610071001d8,
  0xf6628a1612098230420418202180e10071001b8,
  0xf6628a1612098230420418206180e10071001b8,
  0xf6628a1612098230420438206180e10071001b8,
  0xf6628a1612198230430418206080a10071001f8,
  0xf6628a161300c21841840c202080e10063003e8,
  0xf6628a161308c21043041c202080e10033001e8,
  0xf6628b031108421841840c203080610039000f8,
  0xf6638a141609823043041c203080710033001e8,
  0xf6638a161209c21041041c202080e10071001b8,
  0xf6638a161308c21043041c202080e10033001e8,
  0xf6728a121308c01841840c201880310039000f8,
  0xf6728a121308c01841840e201880310039000f8,
  0xf6728a121308c21841840c201880310039000f8,
  0xf6728a121308c21841840e201880310039000f8,
  0xf6728a1612098230420438206080a10071001f8,
  0xf6728a161209823043840c203800230071001d8,
  0xf6728a1612198230420438206080a10071001f8,
  0xf6728a1612198230430418206080a10031001f8,
  0xf6728a161300c21841840c202080e10063001e8,
  0xf6728a161300c21841840c202080e10063003e8,
  0xf6728a161308c21043041c202080e10033001e8,
  0xf6728a161308c21043041c202080e10073001e8,
  0xf6728b021108c21c00840c203880310039000f8,
  0xf6728b021308c218418408207080430061001d8,
  0xf6728b021308c218418408207080430061003d8,
  0xf6728b021308c218418408207080630061003d8,
  0xf6728b030188620c40840c203080610079000f8,
  0xf6728b1213088230420418204181c100a3003a8,
  0xf6728b1213088230420418207000510039000f8,
  0xf6728b1213088230430018207080710027003c8,
  0xf6728b1213088230430418204081c100a3003a8,
  0xf6728b121308c01043040860708061007100178,
  0xf6728b121308c01043041860708061007100178,
  0xf6728b121308c010438408203080610071001f8,
  0xf6728b121308c010438408207080610071001d8,
  0xf6728b121308c01800840e201880310039000f8,
  0xf6728b121308c01801840e201880310039000f8,
  0xf6728b121308c210418408207080430071001d8,
  0xf6728b121308c210418408207080630071001d8,
  0xf6728b121308c218418408207080430071001d8,
  0xf6728b121308c218418408207080630071001d8]

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
theorem remaining_eq : remaining.Perm Queue.queue := by decide +kernel
theorem merge_verified : mergeCheck roots (archive.map Ticket.target) remaining = true :=
  by decide +kernel

theorem complete : roots.Perm (archive.map Ticket.target ++ Queue.queue) :=
  (merge_sound merge_verified).trans (remaining_eq.append_left _)
theorem unique_use : (archive.map Ticket.target ++ Queue.queue).Nodup :=
  complete.nodup root_nodup

def total (f : Ticket → Nat) : List Ticket → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ v => Nat.add (f x) v)

theorem archive_counts : archive.length = 3433 ∧
    total Ticket.leaves archive = 237893 ∧
    total (fun t => if isTransfer t then 1 else 0) archive = 4 := by
  decide +kernel

end
end Thomson18.Tree
