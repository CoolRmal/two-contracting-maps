# A contracting family of two Borel injections

This Lean 4 theorem answers [Benjamin Vejnar’s MathOverflow question](https://mathoverflow.net/questions/489833) for **nonempty perfect compact metric spaces**. These are the nonempty compact metric spaces without isolated points. On this class we prove the stronger conclusion that two Borel injections have disjoint images covering the space and form a contracting family. The diameters of the images under all compositions tend to zero uniformly as the word length increases.

[Two-page proof](paper/two-contracting-maps.pdf) · [Independent statement](Challenge.lean)

The complete [solution](TwoContractingMaps/Main.lean) builds with Lean 4 and Mathlib. The informal proof and Lean development were primarily AI-generated.

## Why the coding matters

A continuous surjection from Cantor space gives every point an address. Choosing an arbitrary address after each application can lose the prefix just added. Instead we choose a Borel set of addresses closed under both prefixing and deleting digits, on which the surjection is bijective. This lets the two prefix maps act directly on the space, even for spaces where continuous self-maps cannot do the job.

- [Seeds](TwoContractingMaps/Seeds.lean) repeats each bit on arbitrarily long blocks to separate tail classes. The note uses zero-run lengths instead.
- [Copies](TwoContractingMaps/Copies.lean) and [Extension](TwoContractingMaps/Extension.lean) make the coding map injective outside the distinguished closed set.
- [Selection](TwoContractingMaps/Selection.lean) selects whole classes one level at a time. [Saturation](TwoContractingMaps/Saturation.lean) verifies Borel measurability.
- [Coding](TwoContractingMaps/Coding.lean) transfers the prefix maps and proves uniform shrinking. [Main](TwoContractingMaps/Main.lean) combines the results.

## Reproduction

Run `lake exe cache get` and `lake build`. The sole proof placeholder is in the independent Challenge. The solution imports no Challenge declarations. Run `./scripts/verify-comparator.sh` on Linux with bubblewrap and the pinned toolchain. The optional `--preliminary` mode is an unsandboxed local check for development only.
