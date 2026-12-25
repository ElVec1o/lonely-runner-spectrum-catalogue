import LRSpectrumFull.SpectrumLaws.Statements
import LRSpectrumFull.SpectrumLaws.KravitzFails
import LRSpectrumFull.SpectrumLaws.KDefs
import LRSpectrumFull.SpectrumLaws.KTable1
import LRSpectrumFull.SpectrumLaws.KTable2
import LRSpectrumFull.SpectrumLaws.KTable3
import LRSpectrumFull.SpectrumLaws.KTable4
import LRSpectrumFull.SpectrumLaws.KTable5
import LRSpectrumFull.SpectrumLaws.KTable6
import LRSpectrumFull.SpectrumLaws.KLaw
import LRSpectrumFull.SpectrumLaws.FanSun
import LRSpectrumFull.SpectrumLaws.Count5

/-!
# Axiom audit of the SpectrumLaws modules

A checked assertion, not a printout.  For each listed module every theorem declared in it is passed to
`Lean.collectAxioms`; the file FAILS TO COMPILE if any theorem depends on an axiom other than `propext`,
`Classical.choice`, `Quot.sound` (in particular `sorryAx`, or `Lean.ofReduceBool` from a `native_decide`).  The
`#print axioms` lines print the main theorems for the log.

Run (after the modules are built), from the `lean/` directory:
`lake env lean LRSpectrumFull/SpectrumLaws/Audit.lean`
-/

open Lean Elab Command

namespace SpectrumLawsAudit

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

def auditModule (m : Name) : CoreM String := do
  let env ← getEnv
  let some idx := env.header.moduleNames.findIdx? (· == m)
    | throwError "module {m} is not imported"
  let md := env.header.moduleData[idx]!
  let mut cnt := 0
  for n in md.constNames do
    if let some ci := env.find? n then
      if ci.isTheorem then
        cnt := cnt + 1
        let ax ← collectAxioms n
        for a in ax do
          unless standard.contains a do
            throwError "AXIOM AUDIT FAILED: {n} depends on {a}"
  return s!"{m}: {cnt} theorems checked, only standard axioms"

end SpectrumLawsAudit

#eval show CoreM Unit from do
  let mods : List Name := [`LRSpectrumFull.SpectrumLaws.Statements,
    `LRSpectrumFull.SpectrumLaws.KravitzFails, `LRSpectrumFull.SpectrumLaws.KDefs,
    `LRSpectrumFull.SpectrumLaws.KTable1, `LRSpectrumFull.SpectrumLaws.KTable2,
    `LRSpectrumFull.SpectrumLaws.KTable3, `LRSpectrumFull.SpectrumLaws.KTable4,
    `LRSpectrumFull.SpectrumLaws.KTable5, `LRSpectrumFull.SpectrumLaws.KTable6,
    `LRSpectrumFull.SpectrumLaws.KLaw, `LRSpectrumFull.SpectrumLaws.FanSun,
    `LRSpectrumFull.SpectrumLaws.Count5]
  for m in mods do
    IO.println (← SpectrumLawsAudit.auditModule m)

-- (1) Kravitz's original conjecture fails for every n ≡ 1 (mod 6), n ≥ 7
#print axioms LRSpectrumFull.SpectrumLaws.kravitz_fails
#print axioms LRSpectrumFull.SpectrumLaws.kravitz_counterexample
#print axioms LRSpectrumFull.SpectrumLaws.kravitz_value_p
#print axioms LRSpectrumFull.SpectrumLaws.kravitz_excess
#print axioms LRSpectrumFull.SpectrumLaws.kravitz_coprime
#print axioms LRSpectrumFull.SpectrumLaws.beta_least_prime
#print axioms LRSpectrumFull.SpectrumLaws.kravitz_fails_7
#print axioms LRSpectrumFull.SpectrumLaws.kravitz_fails_13
#print axioms LRSpectrumFull.SpectrumLaws.kravitz_fails_7_explicit
#print axioms LRSpectrumFull.SpectrumLaws.value_7
#print axioms LRSpectrumFull.SpectrumLaws.value_13

-- (2) the K(n) law (Lemma A) and the family bound
#print axioms LRSpectrumFull.SpectrumLaws.betaSearch_spec
#print axioms LRSpectrumFull.SpectrumLaws.famExc_le_Kc
#print axioms LRSpectrumFull.SpectrumLaws.ktab1a
#print axioms LRSpectrumFull.SpectrumLaws.ktab6c
#print axioms LRSpectrumFull.SpectrumLaws.Kc_211
#print axioms LRSpectrumFull.SpectrumLaws.Kc_212
#print axioms LRSpectrumFull.SpectrumLaws.betaC_eq_betaFam
#print axioms LRSpectrumFull.SpectrumLaws.Kc_table
#print axioms LRSpectrumFull.SpectrumLaws.lemmaA
#print axioms LRSpectrumFull.SpectrumLaws.first_exception
#print axioms LRSpectrumFull.SpectrumLaws.family_value_reduced
#print axioms LRSpectrumFull.SpectrumLaws.famExc_two_le
#print axioms LRSpectrumFull.SpectrumLaws.family_fanSun61
#print axioms LRSpectrumFull.SpectrumLaws.Kc_attained_mod6

-- (3) the five-speed count
#print axioms LRSpectrumFull.SpectrumLaws.spor_facts
#print axioms LRSpectrumFull.SpectrumLaws.sp_inj
#print axioms LRSpectrumFull.SpectrumLaws.dil_cancel
#print axioms LRSpectrumFull.SpectrumLaws.filter_eq_pieces
#print axioms LRSpectrumFull.SpectrumLaws.card_exc5
#print axioms LRSpectrumFull.SpectrumLaws.count5_of_classif

-- (4) Fan-Sun reformulations and consequences
#print axioms LRSpectrumFull.SpectrumLaws.repr_iff_bound
#print axioms LRSpectrumFull.SpectrumLaws.fanSun13_value_iff
#print axioms LRSpectrumFull.SpectrumLaws.fanSun61_value_iff
#print axioms LRSpectrumFull.SpectrumLaws.le_iff_real
#print axioms LRSpectrumFull.SpectrumLaws.violation_bounds
#print axioms LRSpectrumFull.SpectrumLaws.fanSun_gap
#print axioms LRSpectrumFull.SpectrumLaws.fanSun_violation_bounds
