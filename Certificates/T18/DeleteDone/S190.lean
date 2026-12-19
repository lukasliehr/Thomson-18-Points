import T18.DeleteJoin
import T18.DeleteSeg.S190
import T18.DeleteFall.S190.C000
import T18.DeleteHeavy.S190.R389261
import T18.DeleteFall.S190.C002
import T18.DeleteHeavy.S190.R389405
import T18.DeleteFall.S190.C004
import T18.DeleteHeavy.S190.R389432
import T18.DeleteFall.S190.C006
import T18.DeleteHeavy.S190.R389760
import T18.DeleteFall.S190.C008
import T18.DeleteHeavy.S190.R389978
import T18.DeleteFall.S190.C010
import T18.DeleteHeavy.S190.R390171
import T18.DeleteHeavy.S190.R390173
import T18.DeleteFall.S190.C013
import T18.DeleteHeavy.S190.R390301
import T18.DeleteFall.S190.C015
import T18.DeleteHeavy.S190.R390547
import T18.DeleteFall.S190.C017
import T18.DeleteHeavy.S190.R390633
import T18.DeleteFall.S190.C019
import T18.DeleteHeavy.S190.R390635
import T18.DeleteFall.S190.C021
import T18.DeleteHeavy.S190.R390824
import T18.DeleteHeavy.S190.R390825
import T18.DeleteFall.S190.C024
import T18.DeleteHeavy.S190.R390832
import T18.DeleteFall.S190.C026
import T18.DeleteHeavy.S190.R390864
import T18.DeleteFall.S190.C028

/-! The deferred roots of forest segment 190 are solved: 29 pieces in discovery order. -/
noncomputable section
namespace Thomson18.Deletion.Images.Final.S190
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem residual : Forest.Seg.S190.todo =
    (Fall.S190.C000.current ++
    ([0x4150312228158100d7028509d012c1157832a00] ++
    (Fall.S190.C002.current ++
    ([0x4158312228150500d702850dd003c0160901f10] ++
    (Fall.S190.C004.current ++
    ([0x4158312228150500d702850dd00b4405a101708] ++
    (Fall.S190.C006.current ++
    ([0x4150112228150500d702850df00d50055810398] ++
    (Fall.S190.C008.current ++
    ([0x4110312328158500d5028509a00abc5a082b820] ++
    (Fall.S190.C010.current ++
    ([0x4150302328158500d7028509a0881c2a8605590] ++
    ([0x4150302328158520d7028509a082ac10192a860] ++
    (Fall.S190.C013.current ++
    ([0x4150702328158500d7028509c01383143805508] ++
    (Fall.S190.C015.current ++
    ([0x4150502308158500d7028509e0118315783a800] ++
    (Fall.S190.C017.current ++
    ([0x4150512228158520d702850de00d50055810188] ++
    (Fall.S190.C019.current ++
    ([0x4150512228150500d702850de00d50055810398] ++
    (Fall.S190.C021.current ++
    ([0x4150502228158520d702850de08d50055810188] ++
    ([0x4150502228158500d702850de08d50055810388] ++
    (Fall.S190.C024.current ++
    ([0x415450a228150500d7028509a08d5011712a060] ++
    (Fall.S190.C026.current ++
    ([0x4154702328150500d702850de080b8150110a18] ++
    Fall.S190.C028.current)))))))))))))))))))))))))))) := by decide +kernel

theorem completed : Done Whole.census Forest.Seg.S190.todo :=
  (congrArg (Done Whole.census) residual).mpr
    (app Fall.S190.C000.done
    (app Heavy.R389261.done
    (app Fall.S190.C002.done
    (app Heavy.R389405.done
    (app Fall.S190.C004.done
    (app Heavy.R389432.done
    (app Fall.S190.C006.done
    (app Heavy.R389760.done
    (app Fall.S190.C008.done
    (app Heavy.R389978.done
    (app Fall.S190.C010.done
    (app Heavy.R390171.done
    (app Heavy.R390173.done
    (app Fall.S190.C013.done
    (app Heavy.R390301.done
    (app Fall.S190.C015.done
    (app Heavy.R390547.done
    (app Fall.S190.C017.done
    (app Heavy.R390633.done
    (app Fall.S190.C019.done
    (app Heavy.R390635.done
    (app Fall.S190.C021.done
    (app Heavy.R390824.done
    (app Heavy.R390825.done
    (app Fall.S190.C024.done
    (app Heavy.R390832.done
    (app Fall.S190.C026.done
    (app Heavy.R390864.done
    Fall.S190.C028.done))))))))))))))))))))))))))))

#print axioms completed
end Thomson18.Deletion.Images.Final.S190
