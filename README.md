# HindleyMilner

A **Lean 4** implementation and formalization of the **Hindley–Milner type system** and **Algorithm W** type inference, culminating in a proof of **principal types**.

## Overview

This project formalizes:

- A lambda calculus with natural numbers and `let`-polymorphism (`Expr`), monotypes (`Ty`), and polymorphic type schemes (`Scheme`).
- A declarative Hindley–Milner typing relation (`Expr.hasType`).
- Executable algorithms for fresh variable generation (`freshName`), fuel-bounded Robinson unification with occurs-check (`unify`), Algorithm W type inference (`infer`), and principal scheme computation (`principalScheme`).
- The **principality theorem** (`principality`), proving that for any closed expression `e` with inferred principal scheme `s`, `e` has type `t` if and only if `t` is an instantiation of `s`:

```lean
theorem principality (e : Expr) (t : Ty) (s : Scheme) (h : principalScheme e = some s) :
    e.hasType [] t ↔ isInstantiation s t
```

## Project Structure

| File | Description |
| --- | --- |
| `HindleyMilner/Basic.lean` | Core syntax (`Ty`, `Expr`, `Scheme`, `Env`), free variables, generalization (`Ty.generalize`), and fresh instantiation (`Scheme.free_inst`). |
| `HindleyMilner/FreshName.lean` | Fresh type variable generation (`freshName`) and its `freshness` property. |
| `HindleyMilner/Subst.lean` | Type substitutions (`Subst`), application to types/environments, `isInstantiation`, the declarative typing relation (`Expr.hasType`), and substitution lemmas. |
| `HindleyMilner/Unify.lean` | Fuel-bounded first-order unification (`unify` / `unifyFuel`), plus `unify_sound` and `unify_complete`. |
| `HindleyMilner/Infer.lean` | Algorithm W (`infer`), plus `infer_sound` and `infer_complete`. |
| `HindleyMilner/Principal.lean` | Definition of `principalScheme` and the proof of `principality`. |
| `HindleyMilner.lean` | Root library module importing all submodules. |
| `Main.lean` | Executable entry point (`hindleymilner`). |

## Proof Status

- **Proved**
  - `Subst.composition` (`HindleyMilner/Subst.lean`)
  - `Subst.apply_nil` (`HindleyMilner/Subst.lean`)
  - `principality` (`HindleyMilner/Principal.lean`)
- **In Progress (`sorry`)**
  - `freshness` (`HindleyMilner/FreshName.lean`)
  - `Subst.apply_append`, `Subst.apply_arr`, `Subst.apply_iot`, `Subst.apply_congr`, `Subst.exists_restrict`, `hasType_subst` (`HindleyMilner/Subst.lean`)
  - `unify_sound`, `unify_complete` (`HindleyMilner/Unify.lean`)
  - `infer_sound` (proved for `nat`), `infer_complete` (`HindleyMilner/Infer.lean`)

## Building

Requires [elan](https://github.com/leanprover/elan) (the Lean version manager). The pinned toolchain (`leanprover/lean4:v4.36.0`) is specified in `lean-toolchain`.

```bash
# Build the library and executable
lake build

# Run the executable
lake exe hindleymilner
```
