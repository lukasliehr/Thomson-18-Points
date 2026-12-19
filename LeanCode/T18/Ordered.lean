import T18.OrderedExtreme

/-! Section 7.4. Traverse the two explicit ordered stage sequences with
the exceptional-set exclusions as parameters. -/

noncomputable section
namespace Thomson18.Ordered
open CAP.Enum

def Exceptions : Prop := (∀ a ∈ stagesA, StageDone a) ∧ (∀ a ∈ stagesB, StageDone a)

theorem record {r : Queue.Row} (hr : r ∈ Queue.records) (hc : r.graph ∈ Queue.cuts) :
    (r.graph = graphA ∧ r.box = boxA0) ∨ (r.graph = graphB ∧ r.box = boxB0) :=
  by simpa only [recordOK, List.contains_iff_mem, hc, if_true,
    Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq]
    using (allList_iff _ _).mp record_check r hr

theorem final_fit (h : Exceptions) (r : Queue.Row) (hr : r ∈ Queue.records)
    (hc : r.graph ∈ Queue.cuts) (Y : Configuration) (hy : Admissible Y)
    (he : energy Y ≤ U) (hb : Queue.Fits r.box Y) : Queue.Fits Queue.flipBox Y :=
  have hi := (inBox_iff _ _).mpr hb
  (inBox_iff _ _).mp <|
    (record hr hc).elim
      (fun ha => included terminalA (stages_sound hy he stagesA validA chainA h.1 (ha.2 ▸ hi)))
      (fun ha => included terminalB (stages_sound hy he stagesB validB chainB h.2 (ha.2 ▸ hi)))

theorem transport (h : Exceptions) (r : Queue.Row) (hr : r ∈ Queue.records)
    (hc : r.graph ∈ Queue.cuts) (Y : Configuration) (hy : Admissible Y)
    (he : energy Y ≤ U) (hb : Queue.Fits r.box Y) :
    ∃ σ : Equiv.Perm Label, Queue.Fits Queue.flipBox (Y ∘ σ) :=
  ⟨Equiv.refl Label, final_fit h r hr hc Y hy he hb⟩

#print axioms transport
#print axioms group_check
#print axioms extraA
#print axioms extraB
#print axioms counts

end Thomson18.Ordered

