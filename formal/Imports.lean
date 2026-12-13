import Lean
import Direct

-- Fail if the alternative equation proof can see the replaced declarations.
run_cmd do
  let env ← Lean.getEnv
  for name in [`Scott.compact_separator, `Scott.Core.compact_test,
               `Scott.Core.hasGreatest, `Scott.Witness.eq_UI, `Scott.Full.equation] do
    if env.contains name then throwError "Unexpected upstream dependency: {name}"
  unless env.contains `TLCA22.Direct.equation do throwError "Missing direct proof"
