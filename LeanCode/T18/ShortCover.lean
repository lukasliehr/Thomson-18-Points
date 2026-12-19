import T18.ShortFirst
import T18.ShortProposals

/-! Exact target correspondence between the historical archive and the
smaller certificates on the stronger grid. -/
noncomputable section
namespace Thomson18.Faster
open _root_.Thomson18.Tree CAP.Enum
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000

private theorem append_checked {xs ys : List Ticket} (hx : allList valid xs = true)
    (hy : Checked ys) : Checked (xs ++ ys) :=
  fun s hs => (List.mem_append.mp hs).elim ((allList_iff _ _).mp hx s) (hy s)

noncomputable def tail35 := repl35
theorem rest35 : Checked tail35 := (allList_iff _ _).mp valid35
noncomputable def tail34 := repl34 ++ tail35
theorem rest34 : Checked tail34 := append_checked (xs := repl34) valid34 rest35
noncomputable def tail33 := repl33 ++ tail34
theorem rest33 : Checked tail33 := append_checked (xs := repl33) valid33 rest34
noncomputable def tail32 := repl32 ++ tail33
theorem rest32 : Checked tail32 := append_checked (xs := repl32) valid32 rest33
noncomputable def tail31 := repl31 ++ tail32
theorem rest31 : Checked tail31 := append_checked (xs := repl31) valid31 rest32
noncomputable def tail30 := repl30 ++ tail31
theorem rest30 : Checked tail30 := append_checked (xs := repl30) valid30 rest31
noncomputable def tail29 := repl29 ++ tail30
theorem rest29 : Checked tail29 := append_checked (xs := repl29) valid29 rest30
noncomputable def tail28 := repl28 ++ tail29
theorem rest28 : Checked tail28 := append_checked (xs := repl28) valid28 rest29
noncomputable def tail27 := repl27 ++ tail28
theorem rest27 : Checked tail27 := append_checked (xs := repl27) valid27 rest28
noncomputable def tail26 := repl26 ++ tail27
theorem rest26 : Checked tail26 := append_checked (xs := repl26) valid26 rest27
noncomputable def tail25 := repl25 ++ tail26
theorem rest25 : Checked tail25 := append_checked (xs := repl25) valid25 rest26
noncomputable def tail24 := repl24 ++ tail25
theorem rest24 : Checked tail24 := append_checked (xs := repl24) valid24 rest25
noncomputable def tail23 := repl23 ++ tail24
theorem rest23 : Checked tail23 := append_checked (xs := repl23) valid23 rest24
noncomputable def tail22 := repl22 ++ tail23
theorem rest22 : Checked tail22 := append_checked (xs := repl22) valid22 rest23
noncomputable def tail21 := repl21 ++ tail22
theorem rest21 : Checked tail21 := append_checked (xs := repl21) valid21 rest22
noncomputable def tail20 := repl20 ++ tail21
theorem rest20 : Checked tail20 := append_checked (xs := repl20) valid20 rest21
noncomputable def tail19 := repl19 ++ tail20
theorem rest19 : Checked tail19 := append_checked (xs := repl19) valid19 rest20
noncomputable def tail18 := repl18 ++ tail19
theorem rest18 : Checked tail18 := append_checked (xs := repl18) valid18 rest19
noncomputable def tail17 := repl17 ++ tail18
theorem rest17 : Checked tail17 := append_checked (xs := repl17) valid17 rest18
noncomputable def tail16 := repl16 ++ tail17
theorem rest16 : Checked tail16 := append_checked (xs := repl16) valid16 rest17
noncomputable def tail15 := repl15 ++ tail16
theorem rest15 : Checked tail15 := append_checked (xs := repl15) valid15 rest16
noncomputable def tail14 := repl14 ++ tail15
theorem rest14 : Checked tail14 := append_checked (xs := repl14) valid14 rest15
noncomputable def tail13 := repl13 ++ tail14
theorem rest13 : Checked tail13 := append_checked (xs := repl13) valid13 rest14
noncomputable def tail12 := repl12 ++ tail13
theorem rest12 : Checked tail12 := append_checked (xs := repl12) valid12 rest13
noncomputable def tail11 := repl11 ++ tail12
theorem rest11 : Checked tail11 := append_checked (xs := repl11) valid11 rest12
noncomputable def tail10 := repl10 ++ tail11
theorem rest10 : Checked tail10 := append_checked (xs := repl10) valid10 rest11
noncomputable def tail9 := repl9 ++ tail10
theorem rest9 : Checked tail9 := append_checked (xs := repl9) valid9 rest10
noncomputable def tail8 := repl8 ++ tail9
theorem rest8 : Checked tail8 := append_checked (xs := repl8) valid8 rest9
noncomputable def tail7 := repl7 ++ tail8
theorem rest7 : Checked tail7 := append_checked (xs := repl7) valid7 rest8
noncomputable def tail6 := repl6 ++ tail7
theorem rest6 : Checked tail6 := append_checked (xs := repl6) valid6 rest7
noncomputable def tail5 := repl5 ++ tail6
theorem rest5 : Checked tail5 := append_checked (xs := repl5) valid5 rest6
noncomputable def tail4 := repl4 ++ tail5
theorem rest4 : Checked tail4 := append_checked (xs := repl4) valid4 rest5
noncomputable def tail3 := repl3 ++ tail4
theorem rest3 : Checked tail3 := append_checked (xs := repl3) valid3 rest4
noncomputable def tail2 := repl2 ++ tail3
theorem rest2 : Checked tail2 := append_checked (xs := repl2) valid2 rest3
noncomputable def tail1 := repl1 ++ tail2
theorem rest1 : Checked tail1 := append_checked (xs := repl1) valid1 rest2
noncomputable def tail0 := repl0 ++ tail1
theorem rest0 : Checked tail0 := append_checked (xs := repl0) valid0 rest1

theorem exact_cover (hd : Queue.DomainConditions) {xs : List Ticket}
    (hkeys : xs.map Ticket.target = archive.map Ticket.target) (hvalid : Checked xs)
    (hp : ∀ t ∈ xs, Numeric t) : Whole.FirstCut :=
  fun s hs =>
    have hk : s.target ∈ xs.map Ticket.target := hkeys.symm ▸ List.mem_map_of_mem hs
    let ⟨t,ht,he⟩ := List.mem_map.mp hk
    he ▸ rejected hd t (hvalid _ ht) (hp _ ht)

noncomputable def tickets := tail0

theorem same_keys : tickets.map Ticket.target = archive.map Ticket.target := by decide +kernel
theorem checked : Checked tickets := rest0
theorem counts : tickets.length = 3433 ∧ total Ticket.leaves tickets = 23315 :=
  by decide +kernel

def IntegerPrices : Prop := ∀ t ∈ tickets, Numeric t

theorem first_cut (hd : Queue.DomainConditions) (hp : IntegerPrices) : Whole.FirstCut :=
  exact_cover hd same_keys checked hp

#print axioms same_keys
#print axioms counts
#print axioms first_cut
end Thomson18.Faster
