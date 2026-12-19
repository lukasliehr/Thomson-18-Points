import T18.VectorOrdinary

/-! Reassemble the real archive by list appends. The two lists below
contain the unpaid ordinary and extra-histogram blocks at the split.
Six already closed blocks are discharged here, before either list. -/
noncomputable section
namespace Thomson18.Whole.Factor.Permute.Vector.Schedule
open Queue
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 28000

def Route (all ordinary extra : List Block) : Prop :=
  Ready ordinary → Ready extra → Ready all

theorem keep (xs : List Block) : Route xs xs [] := fun h _ => h
theorem later (xs : List Block) : Route xs [] xs := fun _ h => h
theorem closed {xs : List Block} (h : Ready xs) : Route xs [] [] := fun _ _ => h

theorem splice {p q a b c d : List Block} (f : Route p a b) (g : Route q c d) :
    Route (p ++ q) (a ++ c) (b ++ d) :=
  fun u v => join
    (f (fun x h => u x (List.mem_append.mpr (.inl h)))
       (fun x h => v x (List.mem_append.mpr (.inl h))))
    (g (fun x h => u x (List.mem_append.mpr (.inr h)))
       (fun x h => v x (List.mem_append.mpr (.inr h))))

theorem first : Ready blocks0 :=
  fun b hb i hi ht hd => Zonal.Lanes.Batch.block0_routes hd b hb i hi ht

theorem one : Ready [Direct.B001K1X0000.b] :=
  chunk fun i hi ht => simple (Direct.Small.b1 i hi ht)
theorem two : Ready [Direct.B002K0X0000.b] :=
  chunk fun i hi ht => simple (Direct.Small.b2 i hi ht)

def ordinary : List Block := (((((([] ++ ([blocks1.getD 0 ⟨0,0,0⟩] ++ [])) ++ ([] ++ (blocks3 ++ blocks4))) ++ ((blocks5 ++ ([] ++ blocks7)) ++ (blocks8 ++ (blocks9 ++ blocks10)))) ++ (((blocks11 ++ blocks12) ++ (blocks13 ++ (blocks14 ++ blocks15))) ++ ((blocks16 ++ (blocks17 ++ blocks18)) ++ (blocks19 ++ (blocks20 ++ []))))) ++ (((([] ++ []) ++ (blocks24 ++ (blocks25 ++ blocks26))) ++ ((blocks27 ++ (blocks28 ++ blocks29)) ++ (blocks30 ++ (blocks31 ++ blocks32)))) ++ (((blocks33 ++ blocks34) ++ (blocks35 ++ (blocks36 ++ blocks37))) ++ ((blocks38 ++ (blocks39 ++ blocks40)) ++ (blocks41 ++ (blocks42 ++ blocks43)))))) ++ (((((blocks44 ++ blocks45) ++ (blocks46 ++ (blocks47 ++ blocks48))) ++ ((blocks49 ++ (blocks50 ++ blocks51)) ++ (([blocks52.getD 0 ⟨0,0,0⟩] ++ ([] ++ ([blocks52.getD 2 ⟨0,0,0⟩] ++ ([blocks52.getD 3 ⟨0,0,0⟩] ++ ([blocks52.getD 4 ⟨0,0,0⟩] ++ ([blocks52.getD 5 ⟨0,0,0⟩] ++ ([blocks52.getD 6 ⟨0,0,0⟩] ++ [blocks52.getD 7 ⟨0,0,0⟩]))))))) ++ (blocks53 ++ blocks54)))) ++ (((blocks55 ++ blocks56) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ (blocks64 ++ blocks65))))) ++ ((((blocks66 ++ blocks67) ++ (blocks68 ++ (blocks69 ++ blocks70))) ++ ((blocks71 ++ (blocks72 ++ blocks73)) ++ (blocks74 ++ (blocks75 ++ blocks76)))) ++ (((blocks77 ++ (blocks78 ++ blocks79)) ++ (blocks80 ++ (blocks81 ++ blocks82))) ++ ((blocks83 ++ (blocks84 ++ [])) ++ ([] ++ ([] ++ [])))))))
def extra : List Block := (((((([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))) ++ (([] ++ (blocks6 ++ [])) ++ ([] ++ ([] ++ [])))) ++ ((([] ++ []) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))))) ++ ((((blocks22 ++ blocks23) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ [])))) ++ ((([] ++ []) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ [])))))) ++ ((((([] ++ []) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ (([] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ []))))))) ++ ([] ++ [])))) ++ ((([] ++ []) ++ ([] ++ (blocks58 ++ blocks59))) ++ ((blocks60 ++ (blocks61 ++ blocks62)) ++ (blocks63 ++ ([] ++ []))))) ++ (((([] ++ []) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ [])) ++ ([] ++ ([] ++ [])))) ++ ((([] ++ ([] ++ [])) ++ ([] ++ ([] ++ []))) ++ (([] ++ ([] ++ blocks85)) ++ (blocks86 ++ (blocks87 ++ blocks88)))))))
theorem sizes : ordinary.length = 559 ∧ extra.length = 80 ∧ census.length = 645 := by
  decide +kernel

theorem partition (hc : ∀ X, Competitive X → Cover.Constraints X) :
    Route census ordinary extra :=
  (splice (splice (splice (splice (splice (splice (closed first) (splice (keep [blocks1.getD 0 ⟨0,0,0⟩]) (closed one))) (splice (closed two) (splice (keep blocks3) (keep blocks4)))) (splice (splice (keep blocks5) (splice (later blocks6) (keep blocks7))) (splice (keep blocks8) (splice (keep blocks9) (keep blocks10))))) (splice (splice (splice (keep blocks11) (keep blocks12)) (splice (keep blocks13) (splice (keep blocks14) (keep blocks15)))) (splice (splice (keep blocks16) (splice (keep blocks17) (keep blocks18))) (splice (keep blocks19) (splice (keep blocks20) (closed (OrdinaryTail.ready hc))))))) (splice (splice (splice (splice (later blocks22) (later blocks23)) (splice (keep blocks24) (splice (keep blocks25) (keep blocks26)))) (splice (splice (keep blocks27) (splice (keep blocks28) (keep blocks29))) (splice (keep blocks30) (splice (keep blocks31) (keep blocks32))))) (splice (splice (splice (keep blocks33) (keep blocks34)) (splice (keep blocks35) (splice (keep blocks36) (keep blocks37)))) (splice (splice (keep blocks38) (splice (keep blocks39) (keep blocks40))) (splice (keep blocks41) (splice (keep blocks42) (keep blocks43))))))) (splice (splice (splice (splice (splice (keep blocks44) (keep blocks45)) (splice (keep blocks46) (splice (keep blocks47) (keep blocks48)))) (splice (splice (keep blocks49) (splice (keep blocks50) (keep blocks51))) (splice (splice (keep [blocks52.getD 0 ⟨0,0,0⟩]) (splice (closed (Block225.ready hc)) (splice (keep [blocks52.getD 2 ⟨0,0,0⟩]) (splice (keep [blocks52.getD 3 ⟨0,0,0⟩]) (splice (keep [blocks52.getD 4 ⟨0,0,0⟩]) (splice (keep [blocks52.getD 5 ⟨0,0,0⟩]) (splice (keep [blocks52.getD 6 ⟨0,0,0⟩]) (keep [blocks52.getD 7 ⟨0,0,0⟩])))))))) (splice (keep blocks53) (keep blocks54))))) (splice (splice (splice (keep blocks55) (keep blocks56)) (splice (closed MiniBlocks.ready) (splice (later blocks58) (later blocks59)))) (splice (splice (later blocks60) (splice (later blocks61) (later blocks62))) (splice (later blocks63) (splice (keep blocks64) (keep blocks65)))))) (splice (splice (splice (splice (keep blocks66) (keep blocks67)) (splice (keep blocks68) (splice (keep blocks69) (keep blocks70)))) (splice (splice (keep blocks71) (splice (keep blocks72) (keep blocks73))) (splice (keep blocks74) (splice (keep blocks75) (keep blocks76))))) (splice (splice (splice (keep blocks77) (splice (keep blocks78) (keep blocks79))) (splice (keep blocks80) (splice (keep blocks81) (keep blocks82)))) (splice (splice (keep blocks83) (splice (keep blocks84) (later blocks85))) (splice (later blocks86) (splice (later blocks87) (later blocks88))))))))

/-- A proof about only the unpaid pieces. Previous individual keys and
all completed blocks remain available even on a partially paid part. -/
def Rest (input paid : List Block) : Prop :=
  ∀ b ∈ input, b ∉ paid → ∀ i, i < b.n → tag b i = 10 →
    key b i ∉ Tiny.pilot → key b i ∉ Hold.keys → DomainConditions → Rejects (key b i)

theorem consume {xs paid : List Block} (marks : Ready paid) (h : Rest xs paid)
    (hc : ∀ X, Competitive X → Cover.Constraints X) : Ready xs := by
  have used : Done Hold.keys :=
    together (together Progress.combined (Tiny.Ordinary.done hc))
      (together (Tiny.Hold.done hc) (Tiny.SpanSample.done hc))
  intro b hb i hi ht
  by_cases k : b ∈ paid
  · exact marks b k i hi ht
  by_cases u : key b i ∈ Hold.keys
  · exact used _ u
  by_cases f : key b i ∈ Tiny.pilot
  · exact fun _ X hx hg => Tiny.exclude f hx (hc X hx) hg
  exact h b hb k i hi ht f u

theorem finish (left : Ready ordinary) (right : Ready extra)
    (hc : ∀ X, Competitive X → Cover.Constraints X) : FactorChecks census 5 :=
  fun b hb i hi ht => partition hc left right b hb i hi ht fun X hx =>
    let c := hc X hx
    c.separated.geometric hx.1 c.mixed hx.2.2

theorem close {paid : List Block} (ok : Ready paid) (balanced : Ready extra)
    (h : Rest ordinary paid) (hc : ∀ X, Competitive X → Cover.Constraints X) :
    FactorChecks census 5 := finish (consume ok h hc) balanced hc

#print axioms sizes
#print axioms partition
#print axioms close
end Thomson18.Whole.Factor.Permute.Vector.Schedule
