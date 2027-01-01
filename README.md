# Self-Contained Q7D Copy-Lemma Certificates (`DFZ1`, `DFZ2`, `E_k`) for $C_{3b}$ and Cubic Parity-Section Energy

Exact rational, zero-float, independently double-verified certificates (with an `Init`-only Lean 4.37.1 finite certificate checker) establishing two strict improvements on the Katz–Tao / Balog–Szemerédi–Gowers sum–difference hierarchy for arbitrary finite abelian groups (no 2-torsion assumption):

1. **All-Abelian-Groups Sum–Difference Constant $C_{3b}$ (New Upper Bound):**
   $$14603869870143\,H(X - Y) \le 10025575483564\,[H(X) + H(Y)] + 6540859482080\,H(X + Y)$$
   giving
   $$C_{3b} \le \frac{618418847656}{339624880701} \approx 1.8208879348873307$$
   strictly improving Pantano's bound $\frac{229318770171013}{125937880980544} \approx 1.8208879519454527$ by $1.7058122 \times 10^{-8}$ (corresponding GHZ sum–difference rate $2^{C_{3b} - 2} \approx 0.883246440338116$ vs. $0.883246450781436$).

2. **Cubic Parity-Section Energy Bound (`Du + Q7D_chained`, $3J - 2L$):**
   $$\frac{\log_2 E_3(S_f)}{n} \le \frac{365515059065768}{105458214578779} \approx 3.4659704843829147$$
   strictly improving the `Du + Pantano raw` intersection $\frac{2583644635481647}{745430803455218} \approx 3.4659751428381376$ (Bronder, `hexagon:2701.00455v2`) by $4.6584552 \times 10^{-6}$.

---

## Key Mathematical Ingredient

The certificates incorporate two 4-variable, 2-step Copy-Lemma non-Shannon inequalities (`DFZ1` and `DFZ2`) derived on the 7-variable copy prefix `[([1, 8], 6), ([2], 21)]`, alongside the Matúš $E_k$ family ($k \ge 3$). Specifically, the $C_{3b}$ certificate uses `DFZ1` (plus $E_k$ up to $k = 1197$), while the cubic `DuQ7D_A` certificate uses both `DFZ1` and `DFZ2` (plus $E_k$ up to $k = 939$):

- **`DFZ1`** (`56` exact rational terms, `40` positive Shannon terms):
  $$-2 I(a; b) + 4 I(a; b \mid c) + 3 I(a; c \mid b) + I(b; c \mid a) + 2 I(a; b \mid d) + 2 I(c; d) \ge 0$$
- **`DFZ2`** (`58` exact rational terms, `42` positive Shannon terms; not a permutation image of `DFZ1`):
  $$-2 I(a; b) + 4 I(a; b \mid c) + 3 I(a; c \mid b) + I(b; c \mid a) + 2 I(a; c \mid d) + 2 I(b; d) \ge 0$$

Every non-Shannon cut used by either certificate (`DFZ1`, `DFZ2`, base `E_3`, and the symbolic quadratic inductive step `E_k - E_{k-1}` valid for all $k \ge 4$) is bundled directly inside each JSON certificate and verified independently by two zero-float Python verifiers and the Lean 4.37.1 kernel.

---

## Verification & Reproduction

### 1. Independent Zero-Float Python Verifiers (Pure Stdlib, Zero External Files)

```bash
python verifiers/verify_c3b_dfz_primary.py
python verifiers/verify_c3b_dfz_cleanroom.py
```

- `verifiers/verify_c3b_dfz_primary.py`: AST-enforced zero-float verifier (`no float`, `no /`, `no **`, `no assert`) checking both certificates from first principles plus `10/10` planted-error, cross-mode forgery (`BOUND Du` rejected in `C3b` mode), and 2-torsion unimodularity negative controls.
- `verifiers/verify_c3b_dfz_cleanroom.py`: Independent cleanroom implementation using rightmost-pivot integer Hermite Normal Form, strict 7-coordinate form and 4-block cut validation, and explicit $7 \times 7$ matrix symmetries, also AST-audited zero-float.

### 2. Standalone Lean 4.37.1 Finite Certificate Checker (`Init`-Only, Zero Mathlib, Zero `sorry`, Zero `native_decide`)

```bash
cd lean
lake build
```

- **Verified inside the Lean 4 kernel (`lean/C3bQ7DDFZ.lean`):**
  - unimodularity and vertex-preservation of all five guarded Q7D symmetries,
  - the explicit Copy-Lemma derivations of `DFZ1`, `DFZ2`, `E_3`, and the symbolic quadratic inductive step `E_k - E_{k-1}` together with algebraic positivity `quad_pos_of_nonneg` for all $k \ge 4$,
  - explicit $\mathbb{Z}$-span / difference-injectivity closure witnesses for all `366` raw flats (with exact table-length guard `rawFlats.length == 366`) and guarded symmetry paths for all `173` canonical flats across `74` orbit representatives (zero trusted HNF inside Lean),
  - row positivity, CI inventory, allowed-bound enforcement, exact zero non-empty residuals, exact symmetrization, and strict rational comparisons for both `C_3b` (`70` rows, $\max k = 1197$) and `DuQ7D_A` (`71` rows, $\max k = 939$).
- **Scope boundary:** The semantic reduction from arbitrary finite abelian groups to the Q7D Shannon/Copy-Lemma entropy model, distributional symmetry invariance, and Du's cardinality/entropy inequality remain outside this `Init`-only Lean kernel.
- **Axiom audit (`lean/Verify.lean`):** `#guard_msgs in #print axioms` on all `17` exported theorems certifies dependence solely on Lean's standard core axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` and zero `Lean.ofReduceBool`.

---

## Artifact Manifest (LF SHA-256)

All tracked text files use LF line endings (enforced via `.gitattributes`).

| File | SHA-256 (LF) |
| --- | --- |
| `certificates/c3b_q7d_dfz1_k1197_cert.json` | `e75ce90f1ca2ae1d8469ef0b82cde801a85512c55bb707ab26739b00cd1e70d5` |
| `certificates/cubic_du_q7d_dfz12_k939_cert.json` | `843556272497dfae898f58f2c4fe4ffab852478b30e8588f30e33ea903ea42d7` |
| `verifiers/verify_c3b_dfz_primary.py` | `e20906f54974b88666f237288414f403a9f50cb8925f94b136b9c8534a971617` |
| `verifiers/verify_c3b_dfz_cleanroom.py` | `5acbb6949c71b357cc79f3b4f52251d07318e50703ae8af211f0ccf95c587cb3` |
| `lean/C3bQ7DDFZ.lean` | `d70b70d4f0c72ea271ec85e6106f44150a6cd9be8219ff7f585bc0901ef81502` |
| `lean/Verify.lean` | `e6620d6bcb647475c8bfc1687c237056a9cc520340e36856ad9a3dc5c619132f` |

---

## Authorship & AI Contributions

Directed and reviewed by Justin Bronder (`Aargau`, ORCID `0009-0006-0452-8314`).
Copy-Lemma oracle discovery (`DFZ1`, `DFZ2`), exact-rational certificate extraction, primary/cleanroom Python verifiers, and the `Init`-only Lean 4.37.1 finite certificate checker were carried out with Gemini Neon, with independent mathematical replay, adversarial verifier hardening (including the cross-mode `BOUND Du` forgery, cleanroom dimension-7, and Lean raw-table-length audits), and cross-model Gate-2 verification by GPT-6.3 Astra and Claude Mythos 5.2.
