module

import all Defect.AllRecords
import all Defect.Arith
import all Defect.Balance
import all Defect.Bands
import all Defect.Census
import all Defect.Certificates
import all Defect.Composite
import all Defect.Congruence
import all Defect.Count
import all Defect.Counting
import all Defect.Definition
import all Defect.Divisors
import all Defect.Endpoints
import all Defect.Envelope
import all Defect.Even
import all Defect.Exact
import all Defect.Fibers
import all Defect.Fibres
import all Defect.Global
import all Defect.Inner
import all Defect.LargeFinish
import all Defect.LargeMiddle
import all Defect.LargeStart
import all Defect.Match
import all Defect.Orders
import all Defect.OuterWitnesses
import all Defect.Powers
import all Defect.Rows
import all Defect.Second
import all Defect.SecondBase
import all Defect.SecondCubes
import all Defect.SecondMix
import all Defect.SecondPowers
import all Defect.SecondRepeat
import all Defect.SecondSmall
import all Defect.Sharp
import all Defect.Sizes
import all Defect.Slope
import all Defect.SmallCover
import all Defect.SpectrumBridge
import all Defect.SpectrumCensus
import all Defect.SpectrumCodes
import all Defect.SpectrumDecision
import all Defect.SpectrumDivisor
import all Defect.SpectrumEnvelope
import all Defect.SpectrumFinal
import all Defect.SpectrumGap
import all Defect.SpectrumNat
import all Defect.SpectrumOddPart
import all Defect.SpectrumOrbit
import all Defect.SpectrumPack
import all Defect.SpectrumRays
import all Defect.SpectrumRecords
import all Defect.SpectrumRigidity
import all Defect.SpectrumSlope
import all Defect.SpectrumSplit
import all Defect.SpectrumTail
import all Defect.SpectrumUnits
import all Defect.Statement
import all Defect.Towers
import all Defect.Units
import all Defect.Witnesses
import all Defect.Case1_16799
import all Defect.Case2Core
import all Defect.Case2_16799
import all Defect.Case3CertQ1
import all Defect.Case3CertQgt
import all Defect.Case3Core
import all Defect.Case3Enum
import all Defect.Case3EnumData
import all Defect.Case3Refute
import all Defect.Case3_16799
import all Defect.Exact16799
import all Defect.Strata
import all Defect.Witnesses16799
import all Defect.Witnesses720M
import all Defect
import all Solution
meta import Lean

#print axioms A381803.quadratic
#print axioms A381803.gap
#print axioms A381803.bands
#print axioms A381803.residual_quadratic
#print axioms A381803.cubic
#print axioms A381803.second_cubic
#print axioms A381803.uniform_shift
#print axioms A381803.endpoints
#print axioms A381803.ray_formula
#print axioms A381803.outer_counts
#print axioms A381803.inner_witnesses
#print axioms A381803.fiber_16799
#print axioms A381803.fiber_720719999

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isProjectModule (m : Name) : Bool := (`Defect).isPrefixOf m || m == `Solution
  for m in env.header.moduleNames do
    if isProjectModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/Audit.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProjectModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no project declarations were found to audit"
  logInfo m!"Checked {audited} declarations against {permitted}"
