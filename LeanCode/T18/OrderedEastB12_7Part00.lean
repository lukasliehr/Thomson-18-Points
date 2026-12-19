import T18.OrderedEastB12_7Root

namespace Thomson18.Ordered.ExactEast
noncomputable section
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 30000

namespace B12_7
theorem upto8 : Dynamic.Range catalog job 8 := Dynamic.step (m := 0) (n := 8) upto0 (by decide +kernel)
theorem upto16 : Dynamic.Range catalog job 16 := Dynamic.step (m := 8) (n := 8) upto8 (by decide +kernel)
theorem upto24 : Dynamic.Range catalog job 24 := Dynamic.step (m := 16) (n := 8) upto16 (by decide +kernel)
theorem upto32 : Dynamic.Range catalog job 32 := Dynamic.step (m := 24) (n := 8) upto24 (by decide +kernel)
theorem upto40 : Dynamic.Range catalog job 40 := Dynamic.step (m := 32) (n := 8) upto32 (by decide +kernel)
theorem upto48 : Dynamic.Range catalog job 48 := Dynamic.step (m := 40) (n := 8) upto40 (by decide +kernel)
theorem upto56 : Dynamic.Range catalog job 56 := Dynamic.step (m := 48) (n := 8) upto48 (by decide +kernel)
theorem upto64 : Dynamic.Range catalog job 64 := Dynamic.step (m := 56) (n := 8) upto56 (by decide +kernel)
theorem upto72 : Dynamic.Range catalog job 72 := Dynamic.step (m := 64) (n := 8) upto64 (by decide +kernel)
theorem upto80 : Dynamic.Range catalog job 80 := Dynamic.step (m := 72) (n := 8) upto72 (by decide +kernel)
theorem upto88 : Dynamic.Range catalog job 88 := Dynamic.step (m := 80) (n := 8) upto80 (by decide +kernel)
theorem upto96 : Dynamic.Range catalog job 96 := Dynamic.step (m := 88) (n := 8) upto88 (by decide +kernel)
theorem upto104 : Dynamic.Range catalog job 104 := Dynamic.step (m := 96) (n := 8) upto96 (by decide +kernel)
theorem upto112 : Dynamic.Range catalog job 112 := Dynamic.step (m := 104) (n := 8) upto104 (by decide +kernel)
theorem upto120 : Dynamic.Range catalog job 120 := Dynamic.step (m := 112) (n := 8) upto112 (by decide +kernel)
theorem upto128 : Dynamic.Range catalog job 128 := Dynamic.step (m := 120) (n := 8) upto120 (by decide +kernel)
theorem upto136 : Dynamic.Range catalog job 136 := Dynamic.step (m := 128) (n := 8) upto128 (by decide +kernel)
theorem upto144 : Dynamic.Range catalog job 144 := Dynamic.step (m := 136) (n := 8) upto136 (by decide +kernel)
theorem upto152 : Dynamic.Range catalog job 152 := Dynamic.step (m := 144) (n := 8) upto144 (by decide +kernel)
theorem upto160 : Dynamic.Range catalog job 160 := Dynamic.step (m := 152) (n := 8) upto152 (by decide +kernel)
theorem upto168 : Dynamic.Range catalog job 168 := Dynamic.step (m := 160) (n := 8) upto160 (by decide +kernel)
theorem upto176 : Dynamic.Range catalog job 176 := Dynamic.step (m := 168) (n := 8) upto168 (by decide +kernel)
theorem upto184 : Dynamic.Range catalog job 184 := Dynamic.step (m := 176) (n := 8) upto176 (by decide +kernel)
theorem upto192 : Dynamic.Range catalog job 192 := Dynamic.step (m := 184) (n := 8) upto184 (by decide +kernel)
theorem upto200 : Dynamic.Range catalog job 200 := Dynamic.step (m := 192) (n := 8) upto192 (by decide +kernel)
theorem upto208 : Dynamic.Range catalog job 208 := Dynamic.step (m := 200) (n := 8) upto200 (by decide +kernel)
theorem upto209 : Dynamic.Range catalog job 209 := Dynamic.step (m := 208) (n := 1) upto208 (by decide +kernel)

theorem closed : Excluded stageB12 c :=
  Dynamic.certified (D := catalog) (job := job) (n := 209) (t := tape) (root := root)
    grid_ok shape_ok paths upto209

#print axioms closed

end B12_7

end
end Thomson18.Ordered.ExactEast
