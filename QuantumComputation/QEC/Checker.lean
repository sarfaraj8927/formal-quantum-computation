/-
Copyright 2026 Sarfaraj Khan

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import QuantumComputation.QEC.GF2

/-!
# Proof-carrying candidate checking for decoder outputs

Any heuristic search (belief propagation, ordered statistics decoding,
localized clustering) may be unverified; its output is accepted only if
the verified checker confirms `H * e = s`. Theorems:

* `verifyCandidate_sound` (T4a): acceptance implies the syndrome equation.
* `verifyCandidate_complete` (T4b): the syndrome equation implies acceptance.
-/

@[expose] public section

namespace QuantumComputation.QEC.Checker

open QuantumComputation.QEC.GF2

/-- Boolean checker: does candidate error `e` explain syndrome `s` under `H`? -/
def verifyCandidate (H : Mat) (e s : Vec) : Bool :=
  decide (mulVec H e = s)

/-- T4a (soundness): if the checker accepts, the syndrome equation holds. -/
theorem verifyCandidate_sound {H : Mat} {e s : Vec}
    (h : verifyCandidate H e s = true) : mulVec H e = s :=
  of_decide_eq_true h

/-- T4b (completeness): if the syndrome equation holds, the checker accepts. -/
theorem verifyCandidate_complete {H : Mat} {e s : Vec}
    (h : mulVec H e = s) : verifyCandidate H e s = true := by
  simp [verifyCandidate, h]

/-- Corollary: a pipeline filtering all outputs through `verifyCandidate`
can never emit a syndrome-inconsistent candidate, regardless of how its
internal search heuristic behaves. -/
theorem filtered_output_consistent {H : Mat} {e s : Vec}
    (h : verifyCandidate H e s = true) : mulVec H e = s :=
  verifyCandidate_sound h

end QuantumComputation.QEC.Checker
