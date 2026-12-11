/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Clerico2025Optimality.Cle2025.Proposition1
import Clerico2025Optimality.Cle2025.Proposition2
import Clerico2025Optimality.Cle2025.Lemma1
import Clerico2025Optimality.Cle2025.Lemma2
import Clerico2025Optimality.Cle2025.Lemma3
import Clerico2025Optimality.Cle2025.Theorem1
import Clerico2025Optimality.Cle2025.Proposition3
import Clerico2025Optimality.Cle2025.Theorem2
import Clerico2025Optimality.Cle2025.Theorem3
import Clerico2025Optimality.Cle2025.RemarkIIDMaximal
import Clerico2025Optimality.Cle2025.RemarkIIDNotOptimal
import Clerico2025Optimality.Cle2025.AppendixBIsEVarIff
import Clerico2025Optimality.Cle2025.AppendixBExample

/-! # Comparator solution module

The solution side of the [comparator](https://github.com/leanprover/comparator) setup in
`comparator/`: this module imports the project files proving the headline results listed in
`formalization.yaml`, so its environment contains, at the exact names stated (with `sorry`) in
the `comparator/Challenge_*.lean` files, the headline theorems of the paper (see
`comparator/README.md`). -/
