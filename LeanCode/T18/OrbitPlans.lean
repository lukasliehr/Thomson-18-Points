import T18.OrbitBundle2
import T18.OrbitBundle1
import T18.OrbitBundle0
import T18.OrbitArchive
import T18.OrbitG0074714737e1df3f

noncomputable section
namespace Thomson18.OrbitCover.Plan
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option maxRecDepth 30000

def keys : List Nat := [G0074714737e1df3f.key, I0781ff5e49a2c22c.key, Ib00afd9aee014bab.key, I8114b36599a3d932.key, I7feb75c24f154b7c.key, I29842973037b3808.key, I2dd6d63bf20e9542.key, I32cfe053446b1a88.key, I4e72f5a4d14a1018.key, Iaa75e2b328c4f38c.key, I71b46325071147eb.key, I7c56ec6b79860604.key, I2f12143b1f9d1006.key, I5a31e57a4b469f43.key, I2d1afd8b79b51934.key, Ifbfb3ef82304e56b.key]
theorem keys_valid : keys.Nodup ∧ keys ⊆ Queue.trees := by decide +kernel
theorem fresh : keys.all (fun k => !(Leaf.Run.keys.contains k)) = true := by decide +kernel

structure Outstanding : Prop where
  original : Remaining keys
  p0781ff5e49a2c22c : I0781ff5e49a2c22c.cert.Prices
  pb00afd9aee014bab : Ib00afd9aee014bab.cert.Prices
  p8114b36599a3d932 : I8114b36599a3d932.cert.Prices
  p7feb75c24f154b7c : I7feb75c24f154b7c.cert.Prices
  p29842973037b3808 : I29842973037b3808.cert.Prices
  p2dd6d63bf20e9542 : I2dd6d63bf20e9542.cert.Prices
  p32cfe053446b1a88 : I32cfe053446b1a88.cert.Prices
  p4e72f5a4d14a1018 : I4e72f5a4d14a1018.cert.Prices
  paa75e2b328c4f38c : Iaa75e2b328c4f38c.cert.Prices
  p71b46325071147eb : I71b46325071147eb.cert.Prices
  p7c56ec6b79860604 : I7c56ec6b79860604.cert.Prices
  p2f12143b1f9d1006 : I2f12143b1f9d1006.cert.Prices
  p5a31e57a4b469f43 : I5a31e57a4b469f43.cert.Prices
  p2d1afd8b79b51934 : I2d1afd8b79b51934.cert.Prices
  pfbfb3ef82304e56b : Ifbfb3ef82304e56b.cert.Prices

theorem complete (h : Outstanding) : Queue.TreeExclusions :=
  merge (cons G0074714737e1df3f.solved (cons (I0781ff5e49a2c22c.solved h.p0781ff5e49a2c22c) (cons (Ib00afd9aee014bab.solved h.pb00afd9aee014bab) (cons (I8114b36599a3d932.solved h.p8114b36599a3d932) (cons (I7feb75c24f154b7c.solved h.p7feb75c24f154b7c) (cons (I29842973037b3808.solved h.p29842973037b3808) (cons (I2dd6d63bf20e9542.solved h.p2dd6d63bf20e9542) (cons (I32cfe053446b1a88.solved h.p32cfe053446b1a88) (cons (I4e72f5a4d14a1018.solved h.p4e72f5a4d14a1018) (cons (Iaa75e2b328c4f38c.solved h.paa75e2b328c4f38c) (cons (I71b46325071147eb.solved h.p71b46325071147eb) (cons (I7c56ec6b79860604.solved h.p7c56ec6b79860604) (cons (I2f12143b1f9d1006.solved h.p2f12143b1f9d1006) (cons (I5a31e57a4b469f43.solved h.p5a31e57a4b469f43) (cons (I2d1afd8b79b51934.solved h.p2d1afd8b79b51934) (cons (Ifbfb3ef82304e56b.solved h.pfbfb3ef82304e56b) (show Solved [] from fun _ h => nomatch h))))))))))))))))) h.original

#print axioms keys_valid
#print axioms complete
end Thomson18.OrbitCover.Plan
