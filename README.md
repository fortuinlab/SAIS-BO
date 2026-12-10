# SAIS

This repository contains a collection of Python modules for the paper Standard Acquisition is Sufficient for Asynchronous Bayesian Optimization presented as a spotlight at AISTATS 2026.

## 📦 Contents

| File                 | Description                                     |
|----------------------|-------------------------------------------------|
| `main.py`            | Main script to run BO experiments.              |
| `BO.py`              | Core Bayesian Optimization classes and logic.   |
| `acquisition.py`     | Acquisition functions used in BO.               |
| `real_objectives.py/`| Real objective function implementations.        |
| `utils.py`           | Utility functions and helpers.                  |

## ✅ Formal proof of Theorem 2

The directory [`lean/`](lean/) contains a machine-checked proof, in Lean 4 with Mathlib, of the
paper's Theorem 2 (the Bayes simple regret bound for asynchronous UCB), including the lemmas of
Kandasamy et al. (2018) that it relies on. The final theorem is
`GP.bayesSimpleRegret_le_ucb_cube_random` in `lean/AsyncBO/GP/Schedule.lean`; it depends on no
`sorry` and on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. See
[`lean/README.md`](lean/README.md) for the statement, a table mapping its hypotheses to the paper's
assumptions, the places where the formal statement sharpens the paper's wording, and instructions
for checking the proof yourself (`cd lean && lake exe cache get && lake build`).
