/-
  SPDX-License-Identifier: Apache-2.0
  Runs the authoritative audit (`AuditCore.lean`) over every Launch proof module. Sanity imports all statement
  modules, so importing it and AuditCore brings in every proof file; `#launch_proof_audit` fails if any `.lean`
  file in this directory is not imported here.
-/
import PerpUpCurveFirst.LaunchProofs.Sanity
import PerpUpCurveFirst.LaunchProofs.AuditCore

#launch_proof_audit
