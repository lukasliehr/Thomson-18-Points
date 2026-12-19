import T18.OrderedWestB21_2Root

namespace Thomson18.Ordered.ExactWest
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

namespace B21_2
theorem upto8 : Dynamic.Range catalog job 8 := Dynamic.step (m := 0) (n := 8) upto0 (by decide +kernel)
theorem upto16 : Dynamic.Range catalog job 16 := Dynamic.step (m := 8) (n := 8) upto8 (by decide +kernel)
theorem upto24 : Dynamic.Range catalog job 24 := Dynamic.step (m := 16) (n := 8) upto16 (by decide +kernel)
theorem upto32 : Dynamic.Range catalog job 32 := Dynamic.step (m := 24) (n := 8) upto24 (by decide +kernel)
theorem upto40 : Dynamic.Range catalog job 40 := Dynamic.step (m := 32) (n := 8) upto32 (by decide +kernel)
theorem upto48 : Dynamic.Range catalog job 48 := Dynamic.step (m := 40) (n := 8) upto40 (by decide +kernel)
theorem upto56 : Dynamic.Range catalog job 56 := Dynamic.step (m := 48) (n := 8) upto48 (by decide +kernel)
theorem upto64 : Dynamic.Range catalog job 64 := Dynamic.step (m := 56) (n := 8) upto56 (by decide +kernel)
theorem upto72 : Dynamic.Range catalog job 72 := Dynamic.step (m := 64) (n := 8) upto64 (by decide +kernel)

theorem closed : Excluded stageB21 c :=
  Dynamic.certified (D := catalog) (job := job) (n := 72) (t := tape) (root := root)
    grid_ok shape_ok paths upto72

#print axioms closed

end B21_2

end
end Thomson18.Ordered.ExactWest
