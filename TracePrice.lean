import SharpMetricCotype.Price.Statement
import SharpMetricCotype.Block
import Lean

/-! Regression checks for proof dependencies, independent of which modules
are imported. Walk the constants appearing in both types and values. -/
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

open SharpMetricCotype

run_cmd do
  let env ← getEnv
  let two := traceProof env ``Price.two_piece
  let high := traceProof env ``Price.higher_piece
  let upper := traceProof env ``Price.upper_side
  let endpoint := traceProof env ``Price.endpoint
  let above := traceProof env ``Price.above_two
  for n in [``Price.Marker.marked_order, ``Price.Face.signed_bound, ``Price.sharpEven,
            ``Price.block_step] do
    unless upper.contains n && endpoint.contains n && above.contains n do
      throwError m!"Missing sharp upper step {n}"
    logInfo m!"Both upper estimates use {n}"
  for n in [``Admissible.block_step] do
    if upper.contains n || endpoint.contains n || above.contains n then
      throwError m!"Unexpected relaxed recurrence {n}"
    logInfo m!"Neither price theorem uses {n}"
  for n in [``Price.sharpKhintchine, ``Price.Bits.choose_common, ``Price.Bits.advance] do
    unless two.contains n && endpoint.contains n && !high.contains n do
      throwError m!"Expected only in the endpoint obstruction {n}"
    logInfo m!"Endpoint obstruction uses {n}"
  for n in [``Gaussian.Setup.estimate, ``Gaussian.Powers.choice, ``Price.Projected.lift,
            ``Price.Noise.Channel.selected, ``Price.integratedLift, ``Price.clip_signal] do
    unless high.contains n && above.contains n && !two.contains n do
      throwError m!"Expected only above two {n}"
    logInfo m!"Higher obstruction uses {n}"
  for n in [``Price.pool_cotype, ``Price.bundle] do
    unless two.contains n && high.contains n do throwError m!"Missing common step {n}"
    logInfo m!"Both finite constructions use {n}"
  for n in [``Book.Model.first] do
    if high.contains n then throwError m!"Unexpected older smoothing argument {n}"
  let endpointLaws := traceProof env ``Price.two_laws
  let higherLaws := traceProof env ``Price.higher_laws
  for n in [``Price.SumSpace.reflexive, ``Price.assemble_finite, ``Price.obstruction,
            ``Price.excludes_of_maps] do
    unless endpointLaws.contains n && higherLaws.contains n do
      throwError m!"Missing witness dependency {n}"
    logInfo m!"Both witnesses use {n}"
