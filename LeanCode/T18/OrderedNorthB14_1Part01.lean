import T18.OrderedNorthB14_1Part00

namespace Thomson18.Ordered.ExactNorth
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

namespace B14_1
theorem upto328 : Dynamic.Range catalog job 328 := Dynamic.step (m := 320) (n := 8) upto320 (by decide +kernel)
theorem upto336 : Dynamic.Range catalog job 336 := Dynamic.step (m := 328) (n := 8) upto328 (by decide +kernel)
theorem upto344 : Dynamic.Range catalog job 344 := Dynamic.step (m := 336) (n := 8) upto336 (by decide +kernel)
theorem upto352 : Dynamic.Range catalog job 352 := Dynamic.step (m := 344) (n := 8) upto344 (by decide +kernel)
theorem upto359 : Dynamic.Range catalog job 359 := Dynamic.step (m := 352) (n := 7) upto352 (by decide +kernel)

theorem closed : Excluded stageB14 c :=
  Dynamic.certified (D := catalog) (job := job) (n := 359) (t := tape) (root := root)
    grid_ok shape_ok paths upto359

#print axioms closed

end B14_1

end
end Thomson18.Ordered.ExactNorth
