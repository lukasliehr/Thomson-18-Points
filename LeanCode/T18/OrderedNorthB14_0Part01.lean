import T18.OrderedNorthB14_0Part00

namespace Thomson18.Ordered.ExactNorth
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

namespace B14_0
theorem upto328 : Dynamic.Range catalog job 328 := Dynamic.step (m := 320) (n := 8) upto320 (by decide +kernel)
theorem upto336 : Dynamic.Range catalog job 336 := Dynamic.step (m := 328) (n := 8) upto328 (by decide +kernel)
theorem upto344 : Dynamic.Range catalog job 344 := Dynamic.step (m := 336) (n := 8) upto336 (by decide +kernel)
theorem upto352 : Dynamic.Range catalog job 352 := Dynamic.step (m := 344) (n := 8) upto344 (by decide +kernel)
theorem upto360 : Dynamic.Range catalog job 360 := Dynamic.step (m := 352) (n := 8) upto352 (by decide +kernel)
theorem upto368 : Dynamic.Range catalog job 368 := Dynamic.step (m := 360) (n := 8) upto360 (by decide +kernel)
theorem upto376 : Dynamic.Range catalog job 376 := Dynamic.step (m := 368) (n := 8) upto368 (by decide +kernel)
theorem upto384 : Dynamic.Range catalog job 384 := Dynamic.step (m := 376) (n := 8) upto376 (by decide +kernel)
theorem upto392 : Dynamic.Range catalog job 392 := Dynamic.step (m := 384) (n := 8) upto384 (by decide +kernel)
theorem upto400 : Dynamic.Range catalog job 400 := Dynamic.step (m := 392) (n := 8) upto392 (by decide +kernel)
theorem upto408 : Dynamic.Range catalog job 408 := Dynamic.step (m := 400) (n := 8) upto400 (by decide +kernel)
theorem upto416 : Dynamic.Range catalog job 416 := Dynamic.step (m := 408) (n := 8) upto408 (by decide +kernel)
theorem upto424 : Dynamic.Range catalog job 424 := Dynamic.step (m := 416) (n := 8) upto416 (by decide +kernel)
theorem upto432 : Dynamic.Range catalog job 432 := Dynamic.step (m := 424) (n := 8) upto424 (by decide +kernel)
theorem upto440 : Dynamic.Range catalog job 440 := Dynamic.step (m := 432) (n := 8) upto432 (by decide +kernel)
theorem upto448 : Dynamic.Range catalog job 448 := Dynamic.step (m := 440) (n := 8) upto440 (by decide +kernel)
theorem upto456 : Dynamic.Range catalog job 456 := Dynamic.step (m := 448) (n := 8) upto448 (by decide +kernel)
theorem upto464 : Dynamic.Range catalog job 464 := Dynamic.step (m := 456) (n := 8) upto456 (by decide +kernel)
theorem upto472 : Dynamic.Range catalog job 472 := Dynamic.step (m := 464) (n := 8) upto464 (by decide +kernel)
theorem upto480 : Dynamic.Range catalog job 480 := Dynamic.step (m := 472) (n := 8) upto472 (by decide +kernel)
theorem upto488 : Dynamic.Range catalog job 488 := Dynamic.step (m := 480) (n := 8) upto480 (by decide +kernel)
theorem upto496 : Dynamic.Range catalog job 496 := Dynamic.step (m := 488) (n := 8) upto488 (by decide +kernel)
theorem upto498 : Dynamic.Range catalog job 498 := Dynamic.step (m := 496) (n := 2) upto496 (by decide +kernel)

theorem closed : Excluded stageB14 c :=
  Dynamic.certified (D := catalog) (job := job) (n := 498) (t := tape) (root := root)
    grid_ok shape_ok paths upto498

#print axioms closed

end B14_0

end
end Thomson18.Ordered.ExactNorth
