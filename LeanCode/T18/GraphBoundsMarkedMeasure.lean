import T18.GraphBoundsMarkedSwap
open Lean Elab Term

elab "closed_nat% " x:term:max : term => do
  let e ← elabTermEnsuringType x (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let .ok (.lit (.natVal n)) := Kernel.whnf (← getEnv) (← getLCtx) e | throwError "expected closed numeral"
  return mkRawNatLit n

elab "closed_int% " x:term:max : term => do
  let e ← elabTermEnsuringType x (mkConst ``Int)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let env ← getEnv
  let ctx ← getLCtx
  let .ok (.app tag arg) := Kernel.whnf env ctx e | throwError "expected a closed integer"
  let .ok (.lit (.natVal n)) := Kernel.whnf env ctx arg | throwError "expected a numeral"
  unless tag.isConstOf ``Int.ofNat || tag.isConstOf ``Int.negSucc do
    throwError "expected an integer constructor"
  return mkApp tag (mkRawNatLit n)
