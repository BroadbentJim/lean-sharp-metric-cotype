import SharpMetricCotype.Book.Statement
import Lean

/-! A reviewer can check the actual dependencies of the two proofs.
We visit constants in their types and values, following project names.
This file only inspects declarations and is separate from the proofs. -/
open Lean

private def traceProof (env : Environment) (root : Name) : NameSet := Id.run do
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet do
        if (`SharpMetricCotype).isPrefixOf m && !seen.contains m then
          todo := m :: todo
  return seen

run_cmd do
  let env ← getEnv
  let two := traceProof env ``SharpMetricCotype.gaussian_two
  let above := traceProof env ``SharpMetricCotype.gaussian_above_two
  for n in [``SharpMetricCotype.Ranks.noisy_ranks,
            ``SharpMetricCotype.Gaussian.Setup.estimate,
            ``SharpMetricCotype.Gaussian.Powers.choice,
            ``SharpMetricCotype.Gaussian.translate,
            ``SharpMetricCotype.Book.Model.first] do
    unless above.contains n && !two.contains n do throwError m!"Unexpected dependency for {n}"
    logInfo m!"Used above two only  {n}"
  for n in [``SharpMetricCotype.Gaussian.Square.table,
            ``SharpMetricCotype.Gaussian.Square.Data.beat,
            ``SharpMetricCotype.Endpoint.Observation.select] do
    unless two.contains n && !above.contains n do throwError m!"Unexpected dependency for {n}"
    logInfo m!"Used at two only  {n}"
  for n in [``SharpMetricCotype.Gaussian.Tilt.product,
            ``SharpMetricCotype.endpoint_of_finite,
            ``SharpMetricCotype.Endpoint.obstruction] do
    unless two.contains n && above.contains n do throwError m!"Missing common dependency {n}"
    logInfo m!"Used in both proofs  {n}"
