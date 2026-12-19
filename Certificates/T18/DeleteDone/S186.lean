import T18.DeleteJoin
import T18.DeleteSeg.S186
import T18.DeleteFall.S186.C000
import T18.DeleteHeavy.S186.R382004
import T18.DeleteFall.S186.C002
import T18.DeleteHeavy.S186.R382754
import T18.DeleteFall.S186.C004
import T18.DeleteHeavy.S186.R382757
import T18.DeleteFall.S186.C006
import T18.DeleteHeavy.S186.R382784
import T18.DeleteFall.S186.C008
import T18.DeleteHeavy.S186.R382817
import T18.DeleteFall.S186.C010
import T18.DeleteHeavy.S186.R382821
import T18.DeleteFall.S186.C012

/-! The deferred roots of forest segment 186 are solved: 13 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S186
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S186.todo =
    (Fall.S186.C000.current ++
    ([0x491451232a150400601d340560ad4015b001588] ++
    (Fall.S186.C002.current ++
    ([0x41d470a021100400d702051454403bed0412f00] ++
    (Fall.S186.C004.current ++
    ([0x41d0702120108400d702051454403bed0415780] ++
    (Fall.S186.C006.current ++
    ([0x41d0702120108400d702851454403b6d0415780] ++
    (Fall.S186.C008.current ++
    ([0x415451a021100420d702851454403b6f001ab00] ++
    (Fall.S186.C010.current ++
    ([0x4150712120108420d702851454403b6f0015580] ++
    Fall.S186.C012.current)))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S186.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S186.C000.done
    (app Heavy.R382004.done
    (app Fall.S186.C002.done
    (app Heavy.R382754.done
    (app Fall.S186.C004.done
    (app Heavy.R382757.done
    (app Fall.S186.C006.done
    (app Heavy.R382784.done
    (app Fall.S186.C008.done
    (app Heavy.R382817.done
    (app Fall.S186.C010.done
    (app Heavy.R382821.done
    Fall.S186.C012.done))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S186
