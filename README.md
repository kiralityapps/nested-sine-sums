# Nested sine sums: a sharp lower bound and a sharp cutoff

Take the sine of kx again and again, r times in total. Divide by k, and add up k = 1, 2, …, n.
For which r is the total always positive, for every n ≥ 1 and every x strictly between 0 and π?

**Exactly for r ≤ 36.** With 37 or more sines it fails, already for n = 420 at x = 839π/1260, just below 120°.

![36 nested sines stay above zero, 37 do not](figure.png)

For two nested sines there is also a sharp lower bound: for every n ≥ 1 and 0 < x < π,

```math
\sum_{k=1}^{n}\frac{\sin(\sin(kx))}{k} > \frac{1}{2}\sin(x)\left(1+\cos(x)\right)
```

The constant 1/2 cannot be improved.

Both results are proved in Lean 4. The paper is [paper/nested-sine-sums.pdf](paper/nested-sine-sums.pdf).

## Follow-up: one more sine with each term

What if the number of sines grows with the term? One for k = 1, two for k = 2, three for k = 3, and so on:

```math
\sin(x) + \frac{\sin(\sin(2x))}{2} + \frac{\sin(\sin(\sin(3x)))}{3} + \cdots
```

**This is always positive**, for every number of terms and every x strictly between 0 and π. There is no cutoff.

![One more sine with each term stays above zero, 37 sines in every term do not](growing-depth.png)

This is also proved in Lean 4. The paper is [paper/growing-depth.pdf](paper/growing-depth.pdf).

## What is new and what is not

| Result | Source |
|---|---|
| r = 1 is positive | Classical: conjectured by Fejér, proved by Jackson and by Gronwall |
| r = 2 is positive | Conjectured by H. Alzer, recorded by R. B. Paris ([arXiv:2012.01423](https://arxiv.org/abs/2012.01423)). The earliest proof we know of is [Google DeepMind's Lean formalization](https://github.com/google-deepmind/formal-papers-2020/tree/main/arxiv/2012.01423) of Paris's paper, December 2026 |
| The bound with the constant 1/2 | We found no earlier statement |
| The cutoff at 36 | We found no earlier statement |
| One more sine with each term is positive | We found no earlier statement |

Our search covered the usual databases, but not the full text of every paper. If you know of earlier work, please open an issue and it will be credited.

## Status

- The Lean proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
- For 3 ≤ r ≤ 36 the Lean proof is the only complete proof. The first paper gives an outline of it.
- The papers have not been peer reviewed.
- The proofs, including the formal ones, were found and checked with substantial help from an AI system (Claude, made by Anthropic).

## Checking the Lean proof

With [elan](https://github.com/leanprover/elan) installed:

    cd lean
    lake exe cache get
    lake build SineSum.Audit Cutoffs.FinalAudit GrowDepth

Compare the output with `lean/expected-output.txt`. The statements to read are

- `final_statement`, in `lean/Cutoffs/FinalAudit.lean`: the cutoff at 36;
- `sine_sum_lower_bound` and `half_is_best`, in `lean/SineSum/Main.lean`: the bound and its optimality;
- `growing_depth_statement`, in `lean/GrowDepth/FinalAudit.lean`: the follow-up.

## Computer checks

These need Python 3 with sympy, mpmath, numpy and matplotlib. Run them from `checks/`.

- `half_certificate.py`: the exact checks used in Section 4 of the first paper, about half a minute.
- `half_crosscheck.py`, `cutoff_crosscheck.py`, `cutoff_numbers.py`: independent floating-point checks. They are not part of the proofs.
- `figure_cutoff.py`, `figure_growing_depth.py`: draw the pictures above. `figure_growing_depth_sums.py` draws the figure in the second paper.
- `growing_depth_generate.py`: picks the 812 cells of the second paper and writes them as Lean files. Lean checks every cell again.
- `growing_depth_checks.py`: floating-point tests of the second paper's inequalities. Not part of the proof.

## License

The papers, the pictures and this page: [CC BY 4.0](LICENSE). The code in `lean/` and `checks/`: [Apache 2.0](lean/LICENSE).
