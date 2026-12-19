import T18.OrderedTinyInputs

noncomputable section
namespace Thomson18.Tiny.Ordinary
open CAP CAP.Enum Whole
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

theorem cons {x : Batch} {xs : List Batch} (h : checked x = true)
    (t : ∀ b ∈ xs, checked b = true) : ∀ b ∈ x :: xs, checked b = true :=
  fun _ hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ h) (t _)
theorem pass0 : checked batch0 = true := by decide +kernel
theorem pass1 : checked batch1 = true := by decide +kernel
theorem pass2 : checked batch2 = true := by decide +kernel
theorem pass3 : checked batch3 = true := by decide +kernel
theorem pass4 : checked batch4 = true := by decide +kernel
theorem pass5 : checked batch5 = true := by decide +kernel
theorem pass6 : checked batch6 = true := by decide +kernel
theorem pass7 : checked batch7 = true := by decide +kernel
theorem pass8 : checked batch8 = true := by decide +kernel
theorem pass9 : checked batch9 = true := by decide +kernel
theorem pass10 : checked batch10 = true := by decide +kernel
theorem pass11 : checked batch11 = true := by decide +kernel
theorem pass12 : checked batch12 = true := by decide +kernel
theorem pass13 : checked batch13 = true := by decide +kernel
theorem pass14 : checked batch14 = true := by decide +kernel
theorem pass15 : checked batch15 = true := by decide +kernel
theorem pass16 : checked batch16 = true := by decide +kernel
theorem pass17 : checked batch17 = true := by decide +kernel
theorem pass18 : checked batch18 = true := by decide +kernel
theorem pass19 : checked batch19 = true := by decide +kernel
theorem pass20 : checked batch20 = true := by decide +kernel
theorem pass21 : checked batch21 = true := by decide +kernel
theorem pass22 : checked batch22 = true := by decide +kernel
theorem acceptedAll : ∀ b ∈ batches, checked b = true :=
  (cons pass0 (cons pass1 (cons pass2 (cons pass3 (cons pass4 (cons pass5 (cons pass6 (cons pass7 (cons pass8 (cons pass9 (cons pass10 (cons pass11 (cons pass12 (cons pass13 (cons pass14 (cons pass15 (cons pass16 (cons pass17 (cons pass18 (cons pass19 (cons pass20 (cons pass21 (cons pass22 (show ∀ b ∈ ([] : List Batch), checked b = true from fun _ h => nomatch h))))))))))))))))))))))))
#print axioms acceptedAll
end Thomson18.Tiny.Ordinary
