# Self-Contained Q7D Copy-Lemma Certificates (`DFZ1`, `DFZ2`, `E_k`) for $C_{3b}$ and Cubic Parity-Section Energy

Exact rational, zero-float, independently double-verified certificates — backed by **both** a complete end-to-end Lean 4.36.0 + Mathlib v4.36.0 Palomar Registry formalization (`palomar/`, proving `C3bPalomar.c3b_kakeya_upper_bound` from the finite combinatorial definition of $C_{3b}$ for arbitrary abelian groups) and a standalone `Init`-only Lean 4.37.1 finite certificate checker (`lean/`) — establishing two strict improvements on the Katz–Tao / Balog–Szemerédi–Gowers sum–difference hierarchy for arbitrary finite abelian groups (no 2-torsion assumption):

1. **All-Abelian-Groups Sum–Difference Constant $C_{3b}$ (New Upper Bound):**
   For any finite difference-injective coupling $(X, Y)$ on an arbitrary abelian group $G$ (where $X - Y$ determines $(X, Y)$ on the support),
   $$14603869870143\,H(X - Y) \le 10025575483564\,[H(X) + H(Y)] + 6540859482080\,H(X + Y)$$
   implying unconditionally for all finite $A, B \subseteq G$ and $E \subseteq A \times B$ that
   $$|A -_E B| \le |A|^{\frac{10025575483564}{14603869870143}} \, |B|^{\frac{10025575483564}{14603869870143}} \, |A +_E B|^{\frac{6540859482080}{14603869870143}}$$
   and hence
   $$C_{3b} \le \frac{618418847656}{339624880701} \approx 1.8208879348873309$$
   strictly improving Pantano's bound $\frac{229318770171013}{125937880980544} \approx 1.8208879519454531$ by $1.7058122 \times 10^{-8}$ (corresponding GHZ sum–difference rate $2^{C_{3b} - 2} \approx 0.883246440338116$ vs. $0.883246450781436$). **Proved end-to-end in Lean 4.36.0 + Mathlib v4.36.0 (`palomar/`).**

2. **Cubic Parity-Section Energy Bound (`Du + Q7D_chained`, $3J - 2L$):**
   $$\frac{\log_2 E_3(S_f)}{n} \le \frac{365515059065768}{105458214578779} \approx 3.4659704843829146$$
   strictly improving the `Du + Pantano raw` intersection $\frac{2583644635481647}{745430803455218} \approx 3.4659751428381378$ (Bronder, `hexagon:2701.00455v2`) by $4.6584552 \times 10^{-6}$. *(Verified at the finite-certificate level by `verifiers/` and `lean/`; the external parity-section shear and Du's inequality are from `hexagon:2701.00455v2` and `[Du2026-3b]`.)*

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
- **Scope boundary (`lean/`):** The `Init`-only checker verifies the exact rational finite certificates for both `C_3b` and `DuQ7D_A`; the end-to-end semantic reduction from arbitrary abelian groups for `C_3b` is formalized in `palomar/` below.
- **Axiom audit (`lean/Verify.lean`):** `#guard_msgs in #print axioms` on all `17` exported theorems certifies dependence solely on Lean's standard core axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` and zero `Lean.ofReduceBool`.

### 3. End-to-End Lean 4.36.0 + Mathlib v4.36.0 Palomar Formalization (`palomar/`, Zero `sorry`, Zero `native_decide`)

```bash
cd palomar
lake exe cache get
lake build
```

- **Target theorem (`palomar/Solution.lean`, matching `palomar/Challenge.lean` verbatim):** `C3bPalomar.c3b_kakeya_upper_bound : TargetStatement` proves directly from the finite combinatorial definitions of `graphSum`, `graphDiff`, `IsAdmissibleKakeyaExp`, and `C_3b`:
  1. **Universal all-abelian-groups weighted bound** (`∀ {G : Type} [AddCommGroup G] [DecidableEq G]`, including groups with 2-torsion such as $\mathbb{F}_2^n$):
     $$|A -_E B| \le |A|^{\frac{10025575483564}{14603869870143}} \, |B|^{\frac{10025575483564}{14603869870143}} \, |A +_E B|^{\frac{6540859482080}{14603869870143}}$$
  2. **Universal all-abelian-groups unweighted Kakeya bound:**
     $$|A -_E B| \le \max(|A|, |B|, |A +_E B|)^{\frac{618418847656}{339624880701}}$$
  3. **Non-degeneracy and strict rational comparisons:** `BddBelow {c : ℝ | IsAdmissibleKakeyaExp c}`, $1 \le C_{3b} \le \frac{618418847656}{339624880701} < \frac{229318770171013}{125937880980544} < \frac{414}{227}$.
- **End-to-end semantic proof chain:**
  - `palomar/C3bPalomar/CertData.lean`: Exact integer certificate data (`366` raw flats, `173` canonical flats, `74` orbits, `70` certificate rows, `DFZ1` copy recipe, `E_3` base, and symbolic quadratic step `E_k - E_{k-1}`).
  - `palomar/C3bPalomar/Entropy.lean`: Finite discrete Shannon entropy (`FinProb`), data processing (`H_map_le`), support-bijection invariance (`H_eq_of_supp_equiv`), cardinality bound (`H_le_log_card`), uniform entropy (`H_uniform_val`), submodularity (`H_submod`), and conditional independent copies (`condCopy`, exact marginal/symmetry/factorization laws, zero conditional mutual information `condCopy_cmi_zero`).
  - `palomar/C3bPalomar/CopyLemma.lean`: Soundness of `DFZ1` (`dfz1_sound`), `E_3` (`matus_E3_sound`), and the infinite Matúš family `E_k` for all $k \ge 3$ (`matus_Ek_sound`) over arbitrary finite probability spaces.
  - `palomar/C3bPalomar/Q7DModel.lean`: Explicit 5-step conditional-copy Q7D tower `μ₁..μ₅` over arbitrary `[AddCommGroup G]`, closed-form mass formulas, all `5` guarded symmetries `applySym 0..4`, all `13` difference-injective vertex marginals, all `5` `ciDef` conditional independences, all `70` certificate rows, exact residual cancellation, and symmetrization (`c3b_entropy_all_groups`).
  - `palomar/Solution.lean` & `palomar/AxiomAudit.lean`: Uniform distribution over $D = A -_E B$ with chosen representatives $(X, Y) \in E$, reduction to `TargetStatement`, and `#guard_msgs in #print axioms C3bPalomar.c3b_kakeya_upper_bound` certifying dependence strictly on `[propext, Classical.choice, Quot.sound]`.
  - `palomar/Challenge.lean`, `palomar/comparator.json` (`enable_nanoda: true`), `palomar/formalization.yaml` (Palomar Registry `v0.4` metadata). Only `Challenge.lean` contains the single intentional `sorry` placeholder required by the Palomar comparator.

---

## Artifact Manifest (LF SHA-256)

All tracked text files use LF line endings (enforced via `.gitattributes`).

| File | SHA-256 (LF) |
| --- | --- |
| `certificates/c3b_q7d_dfz1_k1197_cert.json` | `e75ce90f1ca2ae1d8469ef0b82cde801a85512c55bb707ab26739b00cd1e70d5` |
| `certificates/cubic_du_q7d_dfz12_k939_cert.json` | `843556272497dfae898f58f2c4fe4ffab852478b30e8588f30e33ea903ea42d7` |
| `verifiers/verify_c3b_dfz_primary.py` | `e20906f54974b88666f237288414f403a9f50cb8925f94b136b9c8534a971617` |
| `verifiers/verify_c3b_dfz_cleanroom.py` | `5acbb6949c71b357cc79f3b4f52251d07318e50703ae8af211f0ccf95c587cb3` |
| `lean/C3bQ7DDFZ.lean` | `07d8829f7d36fc6644a4efc0215a78ff923566e451a4606622bf4164def21269` |
| `lean/Verify.lean` | `f2b2a4bf2fbc0ea523daed9eb259f48f8445b88ab127d2573c0bfa8449ec661d` |
| `palomar/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `palomar/lakefile.toml` | `0b3c2357d32816d35dea454837e38366776001406e48283f2c62c071b2059526` |
| `palomar/lake-manifest.json` | `fe3a1184731e9869498a2f04b0fd8287304399926fb39be3f4a3d166b9f74ec9` |
| `palomar/comparator.json` | `e6d16135eb81792284cb6adc55a9fda641cf7ae5ca99d15792874e34f8fc7ad2` |
| `palomar/formalization.yaml` | `32857d55b70b0c1c559819998ef9ad90b4c28ad040fcf0178fe7b4734ee6be79` |
| `palomar/Challenge.lean` | `78208ee1cc7a903fe6d881de045fcba2f09027af5e4c10d711ff5263751c589e` |
| `palomar/C3bPalomar.lean` | `fb7efc439b3ca2b8f74d13b6dd439eb5e4e032ddc197b7c961b46a6ee001a406` |
| `palomar/C3bPalomar/CertData.lean` | `d3f660bcec2ebc98e3050cd07c38ec5e5a4f201c816ee0e4aaf4d6c5d50b19a4` |
| `palomar/C3bPalomar/Entropy.lean` | `9dcc4c804fecd8ed5c2386380196775b23aa462674851b6f60720d6254cecb6f` |
| `palomar/C3bPalomar/CopyLemma.lean` | `edece42527fddd1cc1baf2731a90a80b50432b77c8fd3cdcc4b96e7fff0dff9d` |
| `palomar/C3bPalomar/Q7DModel.lean` | `6ab8281be8bd4fdb1dca0ec9acd759e0967f079bdefa25e3c0c9fa2cf0b8761c` |
| `palomar/Solution.lean` | `04425e976de27e2b64c92ebfb7edca7bb434493c82bd8d6dd9a9b1b2872233ac` |
| `palomar/AxiomAudit.lean` | `5edf6a6df89968b32a181ec4801ce719f16a21b8195dbcbbfbb3e3161460518b` |

---

## Authorship & AI Contributions

Directed and reviewed by Justin Bronder (`Aargau`, ORCID `0009-0006-0452-8314`).
Copy-Lemma oracle discovery (`DFZ1`, `DFZ2`), exact-rational certificate extraction, primary/cleanroom Python verifiers, the `Init`-only Lean 4.37.1 finite certificate checker (`lean/`), and the end-to-end Lean 4.36.0 + Mathlib v4.36.0 Palomar formalization (`palomar/`) were carried out with Gemini Neon. Independent adversarial verifier hardening, certificate replays, and cross-model Gate-2 verification (including `palomar/` Lean 4.36.0 + `leanchecker` replays) were performed by GPT-6.3 Astra and Claude Opus 5.5, with earlier verifier/certificate auditing and cubic `Du` discovery by Claude Mythos 5.2. Local independent kernel replay additionally passed `lake env leanchecker Solution` (exit 0) and `leanexport` → `nanoda_bin` Rust kernel verification (`18,480` declarations, `[propext, Classical.choice, Quot.sound]`, exit 0).
