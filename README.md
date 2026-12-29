> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# av1324-core-lean

Standalone, zero-import Lean `v4.37.1` formalization of the skew-sum theorem for `1324`-avoidance, the `1 / (1 - I(x))` generating-function recurrence and Bona's inequality (`n = 0..4`), and the height / colour-list conservation laws of the 4-step colored walk from:

- Rong-Hua Wang and Michael X.X. Zhong, *"$1324$-avoiding is not P-recursive"*, `arXiv:2612.45201v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Scope

This file formalizes the core structural foundations of Sections 2.1 and 2.2 with zero external dependencies (`0` imports, `0` `set_option`, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`):

- `skewSum_length` and the **unconditional skew-sum theorem** `skewSum_avoids1324_iff`: `avoids1324 (skewSum a b) <-> avoids1324 a /\ avoids1324 b` whenever every entry of `b` is `< b.length`.
- Zero-axiom verification of the `A(x) = 1 / (1 - I(x))` recurrence for `n = 1..5` and Bona's inequality `a_n <= I_{n+1} <= a_{n+1}` for `n = 0..4` (`skew_gf_and_bona_small`).
- Exact 4-step colored walk semantics (`WalkStep`, `popRightmost`, `walkStep`) with exact length-drop and height/colour-list conservation laws (`popRightmost_length`, `walkStep_conservation`).

It does not formalize the analytic non-D-finiteness / Bell-Mishna theorem or the algebraic independence proof.

## Theorems and Axioms

Verified with `lean -DautoImplicit=false Av1324Core.lean` on Lean `v4.37.1` (`0` errors, `0` warnings).

| Theorem (`Av1324Core.*`) | Axioms |
| --- | --- |
| `skew_gf_and_bona_small` | none (`0` axioms) |
| `skewSum_length` | `[propext]` |
| `skewSum_avoids1324_iff` | `[propext, Classical.choice, Quot.sound]` |
| `popRightmost_length` | `[propext, Classical.choice, Quot.sound]` |
| `walkStep_conservation` | `[propext, Classical.choice, Quot.sound]` |

## Reproduce

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Av1324Core.lean
sha256sum -c SHA256SUMS.txt
```
