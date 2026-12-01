# Featherweight XC (FXC) — Formalisation in Agda

Formalisation of **Featherweight XC (FXC)**, the core calculus of the **eXchange Calculus (XC)**, in **Agda**.

> **Reference Paper:**
> Giorgio Audrito, Roberto Casadei, Ferruccio Damiani, Guido Salvaneschi, Mirko Viroli.\
> *The eXchange Calculus (XC): A functional programming language design for distributed collective systems*.\
> Journal of Systems and Software, Vol. 210, 2024. [DOI: 10.1016/j.jss.2024.111976](https://doi.org/10.1016/j.jss.2024.111976)

---

## Requirements & Type-Checking

* **Agda** (tested on version `2.8.0.2`)

All modules compile with `--cubical-compatible --safe`.\
Some modules require `-WnoUnsupportedIndexedMatch`.

To compile the entire formalisation at once:

```bash
agda Everything.agda
```

Note: agda-stdlib is not required.

---

## Project Structure

| File / Module | Paper Reference | Description |
| :---                   | :---                         | :---                                              |
| `Syntax/Base.agda`     | Section 4.1, Fig. 6 (top)    | Core grammar of FXC                               |
| `Syntax/Closed.agda`   | Section 4.1, Fig. 6 (middle) | Free variables and inductive closedness predicate |
| `Syntax/Sugar.agda`    | Section 4.1, Fig. 6 (bottom) | Syntactic sugar                                   |
| `Examples/Gossip.agda` | Section 3, Example 7         | Encoding of `gossipEver`                          |

---

## Roadmap

- [x] **Syntax (Section 4.1, Fig. 6)**
  - [x] Core AST
  - [x] Free variables and inductive closedness
  - [x] Syntactic sugar
  - [x] Encoding example (`gossipEver`)
- [ ] **Type System (Section 4.2, Fig. 7)**
- [ ] **Big-Step Operational Device Semantics (Section 4.3, Fig. 8), without divergence**
  - [ ] Determinism of Big-Step Operational Device Semantics
  - [ ] Value-tree typing (Fig. 10)
  - [ ] Type Preservation (Theorem 1)
  - [ ] Round Determinism (Theorem 4), without divergence
- [ ] **Denotational Network Semantics (Section 4.3, Defs 1-3)**
  - [ ] Augmented event structures
  - [ ] Properties of Def. 3
  - [ ] Big-Step Operational Device Semantics respects Denotational Network Semantics
  - [ ] Local causality of the local past
  - [ ] Invariance w.r.t. augmented event structure extension
- [ ] **Divergence (Section 5.1, Fig. 11)**
  - [ ] Progress (Lemma 3)
  - [ ] Soundness-May (Theorem 2)
  - [ ] Round Determinism (Theorem 4), with divergence
- [ ] **Self-Stabilisation (Section 5.3, Fig. 12)**
  - [ ] Example of self-stabilising programs (e.g. `distanceTo`) and non self-stabilising (e.g. `gossip`)
