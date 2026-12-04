# lure-stability-lean

A Lean 4 formalisation of the PhD thesis *Absolute stability and input-to-state stability of Lur'e systems* (Elvijs Sarkans, University of Bath, 2014).

The thesis studies Lur'e systems: a linear system in feedback with a static nonlinearity. It proves Aizerman-type absolute stability and input-to-state stability (ISS) criteria in discrete time (Part I), in continuous time (Part II) and for input–output systems (Part III).

The thesis is in [thesis/sarkans-2014-thesis.pdf](thesis/sarkans-2014-thesis.pdf). It is the corrected version from October 2014, and the formalisation follows its numbering.

## Status

[PLAN.md](PLAN.md) tracks progress stage by stage. It also has the conventions, the cited results carried as named hypotheses, and the issues found in the thesis so far.

## Building locally

Install Lean with [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get   # download Mathlib's compiled files
lake build
```

## How verification works

Every stage of the plan is one pull request. A stage is done when:

- CI builds the project against a pinned Mathlib, with warnings (including any `sorry`) treated as errors;
- CI's axiom audit confirms that every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`;
- CI re-checks every declaration with Lean's kernel checker, `leanchecker`;
- any new definition or headline statement comes with a statement card (the thesis wording next to the Lean statement), approved by Elvijs in review.

Lean checks the proofs. The statement cards are the human check that each Lean statement says what the thesis says.
