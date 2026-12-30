# Third-party notices and research credits

This file accompanies the Lean 4 proof of the 15 × 15 Zarankiewicz bound and its optional audit archive. Each license below applies to the indicated third-party material. This notice grants no additional license for new project material.

## Research credits

- **The construction with 145 ones.** [pinetail-a submitted the matrix](https://github.com/daniel-munro/leaps-in-bounds/blob/fc842d169def986ba9802315521ddcd3bfbd10c3/certificates/zarankiewicz/zarankiewicz-15-4-lower-145.yml). The certificate credits the search to the Antigravity AI agent. The proof uses that matrix to establish the lower bound.
- **The 14 × 14 upper bound of 129.** This proof uses [Moshe Barak’s AI-assisted result](https://doi.org/10.5281/zenodo.25423323) and its [Lean certificate](https://github.com/daniel-munro/leaps-in-bounds/pull/665). [Robert Foster independently confirmed the 14 × 14 upper bound](https://mathworld.wolfram.com/ZarankiewiczNumber.html).
- **The previous 15 × 15 upper bound of 147.** Barak derived it by deletion from the order-14 result. See [the certificate submission](https://github.com/daniel-munro/leaps-in-bounds/pull/696) and the [history of the bounds](https://leapsinbounds.org/constants/zarankiewicz-15-4/).
- **This project.** The proposed contribution is a Lean proof that every 15 × 15 binary matrix with at least 146 ones contains an all-ones 4 × 4 submatrix. The organizer selected the question and directed verification. Generative AI developed the arguments, wrote the Lean proofs and checks, ran computations and drafted the documentation. The proof is offered for independent review. No endorsement, priority or acceptance by a registry is claimed.

## Reporting missing or incorrect credits

If a source is missing or credited incorrectly, please open an issue in this repository. Include the relevant file path and, if available, a link or citation to the original source.

## Leaps in Bounds · MIT

Daniel Munro and Leaps in Bounds contributors, [*Leaps in Bounds: progress on mathematical constants*](https://doi.org/10.5281/zenodo.25587743). [Pinned revision](https://github.com/daniel-munro/leaps-in-bounds/tree/fc842d169def986ba9802315521ddcd3bfbd10c3).

The distribution uses the [matrix and order-14 certificates](https://github.com/daniel-munro/leaps-in-bounds/tree/fc842d169def986ba9802315521ddcd3bfbd10c3/certificates/zarankiewicz), a subset of the [order-14 proof](https://github.com/daniel-munro/leaps-in-bounds/tree/fc842d169def986ba9802315521ddcd3bfbd10c3/formal/LeapsInBounds/Proofs/Z14129), the [statement](https://github.com/daniel-munro/leaps-in-bounds/blob/fc842d169def986ba9802315521ddcd3bfbd10c3/formal/LeapsInBounds/Statements/Zarankiewicz.lean), [checking functions](https://github.com/daniel-munro/leaps-in-bounds/blob/fc842d169def986ba9802315521ddcd3bfbd10c3/scripts/check_lean.lean) and [build settings](https://github.com/daniel-munro/leaps-in-bounds/tree/fc842d169def986ba9802315521ddcd3bfbd10c3/formal). The project adapts the upstream `Bridge.lean` in `Std14.lean` for its list-based definitions. The row masks in `Witness.lean` encode the submitted matrix with column zero in the least significant bit.

The original notice is retained in `lean/ext14/LICENSE` and `lean/official/LICENSE` in the main repository and in the corresponding `v4/audit/` directories in the audit archive.

```text
MIT License

Copyright (c) 2025 Daniel Munro

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## Exported Lean declarations · Apache License 2.0

The project used lean4export 3.1.0 to serialize the proof and its dependencies. The generated Board15 export, its Exact15 prefix and the separate BoardRules export in the audit materials contain declarations from upstream libraries. The export process changes their representation to Lean export records. The following sources identify the libraries and their terms.

- [leanprover/lean4](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` · [License](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/LICENSE)
- [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` · [License](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE)
- [leanprover-community/batteries](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) at `b4b25a3886a16daacaf6615c2eea7170a6e8f458` · [License](https://github.com/leanprover-community/batteries/blob/b4b25a3886a16daacaf6615c2eea7170a6e8f458/LICENSE)

The mathlib Community, [*The Lean Mathematical Library*](https://doi.org/10.1145/3372885.3373824), CPP 2020.

<details>
<summary>Upstream notices for modules identifiable from private declaration names</summary>

The following credits group source headers by module. A private declaration name records a module path in the export. Other declarations may lack this information. For complete source information see the pinned projects above.

### leanprover/lean4

- Copyright (c) 2014 Floris van Doorn (c) 2016 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura, Jeremy Avigad, Mario Carneiro, Floris van Doorn.  
  `Init.Data.Nat.Lemmas`
- Copyright (c) 2014 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Floris van Doorn, Leonardo de Moura.  
  `Init.Data.Nat.Basic`
- Copyright (c) 2014 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura.  
  `Init.Core`, `Init.WF`
- Copyright (c) 2014 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura, Mario Carneiro.  
  `Init.Data.Option.Basic`
- Copyright (c) 2014 Parikshit Khanna. All rights reserved.  
  Authors listed in the corresponding headers include Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro.  
  `Init.Data.List.Count`, `Init.Data.List.Nat.Range`, `Init.Data.List.Nat.TakeDrop`, `Init.Data.List.Pairwise`, `Init.Data.List.Range`, `Init.Data.List.TakeDrop`
- Copyright (c) 2014 Parikshit Khanna. All rights reserved.  
  Authors listed in the corresponding headers include Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro, Kim Morrison.  
  `Init.Data.List.Lemmas`, `Init.Data.List.Sublist`
- Copyright (c) 2014 Parikshit Khanna. All rights reserved.  
  Authors listed in the corresponding headers include Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro, Kim Morrison, Jannis Limperg.  
  `Init.Data.List.Find`
- Copyright (c) 2014 Parikshit Khanna. All rights reserved.  
  Authors listed in the corresponding headers include Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro, Yury Kudryashov.  
  `Init.Data.List.Erase`
- Copyright (c) 2015 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura, Jeremy Avigad, Mario Carneiro.  
  `Init.Data.List.Perm`
- Copyright (c) 2016 Jeremy Avigad. All rights reserved.  
  Authors listed in the corresponding headers include Jeremy Avigad, Deniz Aydin, Floris van Doorn, Mario Carneiro.  
  `Init.Data.Int.Lemmas`, `Init.Data.Int.Order`, `Init.Data.Int.Pow`
- Copyright (c) 2016 Jeremy Avigad. All rights reserved.  
  Authors listed in the corresponding headers include Jeremy Avigad, Mario Carneiro.  
  `Init.Data.Int.DivMod.Bootstrap`
- Copyright (c) 2016 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura.  
  `Init.Data.List.Basic`, `Init.Data.Nat.Div.Basic`, `Init.Data.Repr`
- Copyright (c) 2016 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura, Jeremy Avigad, Mario Carneiro.  
  `Init.Data.Nat.Compare`, `Init.Data.Nat.Dvd`, `Init.Data.Nat.MinMax`
- Copyright (c) 2017 Johannes Hölzl. All rights reserved.  
  Authors listed in the corresponding headers include Johannes Hölzl.  
  `Init.Data.Subtype.Basic`
- Copyright (c) 2017 Mario Carneiro. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro.  
  `Init.Data.Option.Lemmas`
- Copyright (c) 2019 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura.  
  `Init.Data.Nat.Bitwise.Basic`
- Copyright (c) 2020 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura, Mario Carneiro.  
  `Init.Classical`, `Init.GetElem`, `Init.Prelude`
- Copyright (c) 2021 Eric Rodriguez. All rights reserved.  
  Authors listed in the corresponding headers include Eric Rodriguez.  
  `Init.Data.NeZero`
- Copyright (c) 2021 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Dany Fabian, Sebastian Ullrich.  
  `Init.Data.Ord.Basic`
- Copyright (c) 2021 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Gabriel Ebner, Robin Arnez.  
  `Init.Data.Nat.Log2`
- Copyright (c) 2021 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Jeremy Avigad, Leonardo de Moura, Mario Carneiro, Markus Himmel.  
  `Init.Data.Nat.Gcd`
- Copyright (c) 2021 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura.  
  `Init.SimpLemmas`
- Copyright (c) 2022 Mario Carneiro. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro, Kim Morrison.  
  `Init.Data.Array.Lemmas`
- Copyright (c) 2022 Mario Carneiro. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro, Leonardo de Moura.  
  `Init.Data.Fin.Lemmas`
- Copyright (c) 2022 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Dany Fabian.  
  `Init.Data.AC`
- Copyright (c) 2022 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura.  
  `Init.Data.Nat.Internal.Linear`, `Init.Data.Prod`
- Copyright (c) 2023 François G. Dorais. All rights reserved.  
  Authors listed in the corresponding headers include François G. Dorais.  
  `Init.Data.Fin.Fold`
- Copyright (c) 2023 Lean FRO, LLC. All rights reserved.  
  Authors listed in the corresponding headers include Kim Morrison.  
  `Init.Omega.Constraint`, `Init.Omega.Int`, `Init.Omega.IntList`
- Copyright (c) 2023 Mario Carneiro. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro.  
  `Init.Data.List.Attach`
- Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura.  
  `Init.Grind.Norm`
- Copyright (c) 2024 Lean FRO, LLC. All rights reserved.  
  Authors listed in the corresponding headers include Joe Hendrix.  
  `Init.Data.Nat.Bitwise.Lemmas`
- Copyright (c) 2024 Lean FRO, LLC. All rights reserved.  
  Authors listed in the corresponding headers include Kim Morrison.  
  `Init.Data.Nat.Mod`
- Copyright (c) 2024 Lean FRO, LLC. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura, Jeremy Avigad, Floris van Doorn, Mario Carneiro.  
  `Init.PropLemmas`
- Copyright (c) 2024 Lean FRO. All rights reserved.  
  Authors listed in the corresponding headers include Kim Morrison.  
  `Init.Data.Int.LemmasAux`, `Init.Data.List.Sort.Basic`
- Copyright (c) 2024 Lean FRO. All rights reserved.  
  Authors listed in the corresponding headers include Kim Morrison, Eric Wieser, François G. Dorais.  
  `Init.Data.List.Sort.Lemmas`
- Copyright (c) 2024 Lean FRO. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro, Kim Morrison.  
  `Init.Data.List.OfFn`
- Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura.  
  `Init.Data.Int.Linear`
- Copyright (c) 2025 Lean FRO, LLC. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura, Jeremy Avigad, Mario Carneiro, Paul Reichert.  
  `Init.Data.Int.Compare`
- Copyright (c) 2025 Lean FRO, LLC. All rights reserved.  
  Authors listed in the corresponding headers include Paul Reichert.  
  `Init.Data.Nat.Order`, `Init.Data.Order.Factories`, `Init.Data.Order.FactoriesExtra`, `Init.Data.Order.Lemmas`, `Init.Data.Order.LemmasExtra`
- Copyright (c) 2025 Lean FRO, LLC. or its affiliates. All Rights Reserved.  
  Authors listed in the corresponding headers include Kim Morrison.  
  `Init.GrindInstances.Ring.Nat`
- Copyright (c) 2026 Lean FRO, LLC. All rights reserved.  
  Authors listed in the corresponding headers include Julia M. Himmel.  
  `Init.Data.Fin.MinMax`, `Init.Data.Fin.Package`

### leanprover-community/mathlib4

- Copyright (c) 2014 Jeremy Avigad. All rights reserved.  
  Authors listed in the corresponding headers include Jeremy Avigad, Leonardo de Moura, Simon Hudon, Mario Carneiro.  
  `Mathlib.Algebra.Group.Monoid`
- Copyright (c) 2014 Jeremy Avigad. All rights reserved.  
  Authors listed in the corresponding headers include Jeremy Avigad, Mario Carneiro.  
  `Mathlib.Order.Basic`
- Copyright (c) 2014 Parikshit Khanna. All rights reserved.  
  Authors listed in the corresponding headers include Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro.  
  `Mathlib.Data.List.Count`
- Copyright (c) 2014 Parikshit Khanna. All rights reserved.  
  Authors listed in the corresponding headers include Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro, Kim Morrison.  
  `Mathlib.Data.List.Lattice`
- Copyright (c) 2015 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura, Jeremy Avigad, Mario Carneiro.  
  `Mathlib.Data.List.Perm.Lattice`
- Copyright (c) 2015 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro.  
  `Mathlib.Data.Finset.Basic`, `Mathlib.Data.Finset.Defs`, `Mathlib.Data.Finset.Empty`, `Mathlib.Data.Finset.Filter`, `Mathlib.Data.Finset.Image`, `Mathlib.Data.Finset.Insert`, `Mathlib.Data.Finset.Lattice.Basic`, `Mathlib.Data.Finset.SDiff`
- Copyright (c) 2015 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro.  
  `Mathlib.Data.Multiset.AddSub`, `Mathlib.Data.Multiset.Count`, `Mathlib.Data.Multiset.Defs`, `Mathlib.Data.Multiset.UnionInter`, `Mathlib.Data.Multiset.ZeroCons`
- Copyright (c) 2015 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro, Rudy Peterson.  
  `Mathlib.Data.Multiset.Filter`
- Copyright (c) 2016 Jeremy Avigad. All rights reserved.  
  Authors listed in the corresponding headers include Jeremy Avigad, Leonardo de Moura.  
  `Mathlib.Basic.Logic.Basic`
- Copyright (c) 2016 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura.  
  `Mathlib.Order.Defs.PartialOrder`
- Copyright (c) 2017 Johannes Hölzl. All rights reserved.  
  Authors listed in the corresponding headers include Johannes Hölzl.  
  `Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Algebra.BigOperators.Group.Finset.Sigma`, `Mathlib.Data.Prod.Basic`, `Mathlib.Data.Sigma.Basic`, `Mathlib.Order.Defs.Lattice`
- Copyright (c) 2017 Johannes Hölzl. All rights reserved.  
  Authors listed in the corresponding headers include Johannes Hölzl, Bryan Gin-ge Chen.  
  `Mathlib.Order.BooleanAlgebra.Basic`
- Copyright (c) 2017 Mario Carneiro. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro.  
  `Mathlib.Data.Finset.BooleanAlgebra`, `Mathlib.Data.Finset.Union`, `Mathlib.Data.List.Infix`, `Mathlib.Data.Multiset.FinsetOps`
- Copyright (c) 2017 Mario Carneiro. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro, Rudy Peterson.  
  `Mathlib.Data.Multiset.Bind`
- Copyright (c) 2017 Mario Carneiro. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro, Yaël Dillies, Bhavik Mehta.  
  `Mathlib.Data.Finset.Sigma`
- Copyright (c) 2018 Mario Carneiro. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro.  
  `Mathlib.Data.List.Dedup`
- Copyright (c) 2018 Mario Carneiro. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro, Kenny Lau.  
  `Mathlib.Data.List.Nodup`
- Copyright (c) 2022 Eric Rodriguez. All rights reserved.  
  Authors listed in the corresponding headers include Eric Rodriguez.  
  `Mathlib.Data.Fin.SuccPred`
- Copyright (c) 2022 Yaël Dillies. All rights reserved.  
  Authors listed in the corresponding headers include Yaël Dillies.  
  `Mathlib.Order.Heyting.Basic`

### leanprover-community/batteries

- Copyright (c) 2014 Parikshit Khanna. All rights reserved.  
  Authors listed in the corresponding headers include Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro.  
  `Batteries.Data.List.Lemmas`
- Copyright (c) 2015 Microsoft Corporation. All rights reserved.  
  Authors listed in the corresponding headers include Leonardo de Moura, Jeremy Avigad, Mario Carneiro.  
  `Batteries.Data.List.Perm`
- Copyright (c) 2018 Mario Carneiro. All rights reserved.  
  Authors listed in the corresponding headers include Mario Carneiro, James Gallicchio.  
  `Batteries.Data.List.Pairwise`

</details>

### Additional Mathlib sources identified from public declarations

These examples supplement the modules identified by private names above. Each link points to the source at the Mathlib revision used for Board15. The table gives one exported declaration per module and preserves the corresponding header credits. Other dependencies may also contribute declarations.

| Mathlib source | Declaration in Board15 | Copyright notice | Authors |
| --- | --- | --- | --- |
| [`Mathlib.Data.Finset.Prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Prod.lean) | `Finset.mem_product` | Copyright (c) 2017 Microsoft Corporation. All rights reserved. | Johannes Hölzl, Mario Carneiro, Oliver Nash |
| [`Mathlib.Data.Finset.Card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Card.lean) | `Finset.card` | Copyright (c) 2015 Microsoft Corporation. All rights reserved. | Leonardo de Moura, Jeremy Avigad |
| [`Mathlib.Data.Finset.Attach`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Attach.lean) | `Finset.attach` | Copyright (c) 2015 Microsoft Corporation. All rights reserved. | Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro |
| [`Mathlib.Data.Finset.Erase`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Erase.lean) | `Finset.erase` | Copyright (c) 2015 Microsoft Corporation. All rights reserved. | Leonardo de Moura, Jeremy Avigad, Minchao Wu, Mario Carneiro |
| [`Mathlib.Data.Fintype.Defs`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Defs.lean) | `Finset.univ` | Copyright (c) 2017 Mario Carneiro. All rights reserved. | Mario Carneiro |
| [`Mathlib.Data.Fintype.Card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Card.lean) | `Fintype.card` | Copyright (c) 2017 Mario Carneiro. All rights reserved. | Mario Carneiro |
| [`Mathlib.Data.Fintype.Prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fintype/Prod.lean) | `instFintypeProd` | Copyright (c) 2017 Mario Carneiro. All rights reserved. | Mario Carneiro |

Released under Apache 2.0 license as described in the file LICENSE.

### Apache License, Version 2.0

The appendix is part of the standard license text. Its sample notice is a template.

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```
