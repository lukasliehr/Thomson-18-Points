import T18.OrbitPlans
import T18.StrongJobs.G9744353c65a44f17.Sound
import T18.StrongJobs.G0781ff5e49a2c22c.Sound
import T18.StrongJobs.G09e2cd3e2adc3abd.Sound
import T18.StrongJobs.G0d84b64b5a69514b.Sound
import T18.StrongJobs.G29842973037b3808.Sound
import T18.StrongJobs.G2d3b43adecd317a5.Sound
import T18.StrongJobs.G2dd6d63bf20e9542.Sound
import T18.StrongJobs.G7feb75c24f154b7c.Sound
import T18.StrongJobs.G8114b36599a3d932.Sound
import T18.StrongJobs.G8d48ac10a957ac4d.Sound
import T18.StrongJobs.Gb00afd9aee014bab.Sound

noncomputable section
namespace Thomson18.StrongPrice.Joined11
open OrbitCover
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
set_option Elab.async false

noncomputable def keys := [OrbitCover.G0074714737e1df3f.key, StrongPrice.G0781ff5e49a2c22c.key, StrongPrice.Gb00afd9aee014bab.key, StrongPrice.G8114b36599a3d932.key, StrongPrice.G7feb75c24f154b7c.key, StrongPrice.G29842973037b3808.key, StrongPrice.G2dd6d63bf20e9542.key, OrbitCover.I32cfe053446b1a88.key, OrbitCover.I4e72f5a4d14a1018.key, OrbitCover.Iaa75e2b328c4f38c.key, OrbitCover.I71b46325071147eb.key, OrbitCover.I7c56ec6b79860604.key, OrbitCover.I2f12143b1f9d1006.key, OrbitCover.I5a31e57a4b469f43.key, OrbitCover.I2d1afd8b79b51934.key, OrbitCover.Ifbfb3ef82304e56b.key, StrongPrice.G9744353c65a44f17.key, StrongPrice.G09e2cd3e2adc3abd.key, StrongPrice.G0d84b64b5a69514b.key, StrongPrice.G2d3b43adecd317a5.key, StrongPrice.G8d48ac10a957ac4d.key]

theorem valid : keys.Nodup ∧ keys ⊆ Queue.trees := by decide +kernel
theorem fresh : keys.all (fun k => !(Leaf.Run.keys.contains k)) = true := by decide +kernel
structure Outstanding : Prop where
  rest : OrbitCover.Remaining keys
  p32cfe053446b1a88 : OrbitCover.I32cfe053446b1a88.cert.Prices
  p4e72f5a4d14a1018 : OrbitCover.I4e72f5a4d14a1018.cert.Prices
  paa75e2b328c4f38c : OrbitCover.Iaa75e2b328c4f38c.cert.Prices
  p71b46325071147eb : OrbitCover.I71b46325071147eb.cert.Prices
  p7c56ec6b79860604 : OrbitCover.I7c56ec6b79860604.cert.Prices
  p2f12143b1f9d1006 : OrbitCover.I2f12143b1f9d1006.cert.Prices
  p5a31e57a4b469f43 : OrbitCover.I5a31e57a4b469f43.cert.Prices
  p2d1afd8b79b51934 : OrbitCover.I2d1afd8b79b51934.cert.Prices
  pfbfb3ef82304e56b : OrbitCover.Ifbfb3ef82304e56b.cert.Prices

theorem discharge (h : Outstanding) : Queue.TreeExclusions :=
  OrbitCover.merge (OrbitCover.cons OrbitCover.G0074714737e1df3f.solved (OrbitCover.cons StrongPrice.G0781ff5e49a2c22c.solved (OrbitCover.cons StrongPrice.Gb00afd9aee014bab.solved (OrbitCover.cons StrongPrice.G8114b36599a3d932.solved (OrbitCover.cons StrongPrice.G7feb75c24f154b7c.solved (OrbitCover.cons StrongPrice.G29842973037b3808.solved (OrbitCover.cons StrongPrice.G2dd6d63bf20e9542.solved (OrbitCover.cons (OrbitCover.I32cfe053446b1a88.solved h.p32cfe053446b1a88) (OrbitCover.cons (OrbitCover.I4e72f5a4d14a1018.solved h.p4e72f5a4d14a1018) (OrbitCover.cons (OrbitCover.Iaa75e2b328c4f38c.solved h.paa75e2b328c4f38c) (OrbitCover.cons (OrbitCover.I71b46325071147eb.solved h.p71b46325071147eb) (OrbitCover.cons (OrbitCover.I7c56ec6b79860604.solved h.p7c56ec6b79860604) (OrbitCover.cons (OrbitCover.I2f12143b1f9d1006.solved h.p2f12143b1f9d1006) (OrbitCover.cons (OrbitCover.I5a31e57a4b469f43.solved h.p5a31e57a4b469f43) (OrbitCover.cons (OrbitCover.I2d1afd8b79b51934.solved h.p2d1afd8b79b51934) (OrbitCover.cons (OrbitCover.Ifbfb3ef82304e56b.solved h.pfbfb3ef82304e56b) (OrbitCover.cons StrongPrice.G9744353c65a44f17.solved (OrbitCover.cons StrongPrice.G09e2cd3e2adc3abd.solved (OrbitCover.cons StrongPrice.G0d84b64b5a69514b.solved (OrbitCover.cons StrongPrice.G2d3b43adecd317a5.solved (OrbitCover.cons StrongPrice.G8d48ac10a957ac4d.solved (show OrbitCover.Solved [] from fun _ h => nomatch h)))))))))))))))))))))) h.rest

#print axioms valid
#print axioms discharge
end Thomson18.StrongPrice.Joined11
