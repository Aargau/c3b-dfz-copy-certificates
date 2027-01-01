module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod

/-!
# Challenge: All-Abelian-Groups Upper Bound `C_3b <= 618418847656 / 339624880701`

End-to-end Lean 4.36.0 + Mathlib v4.36.0 formalization of `teorth/optimizationproblems`
constant `3b` (the Kakeya-type sum-difference constant `C_3b = SD({0, 1, ∞}; -1)`),
strictly improving both the unstarred Palomar bound `414 / 227` (`[Du2026-3b]`) and
the starred bound `229318770171013 / 125937880980544` (`[Pan2026-3b]`) without
assuming the absence of 2-torsion:

  `|A -_E B| <= |A|^(10025575483564/14603869870143) * |B|^(10025575483564/14603869870143) * |A +_E B|^(6540859482080/14603869870143)`
  `C_3b <= 618418847656 / 339624880701 = 1.820887934887330... < 229318770171013 / 125937880980544 < 414 / 227`

valid in every abelian group `G : Type` with `[AddCommGroup G]` (including `ℝ`, `ℤ`, and `𝔽₂ⁿ`).
-/

@[expose] public section

namespace C3bPalomar

/-- Partial sumset `A +_E B := {a + b | (a, b) ∈ E}`. -/
def graphSum {G : Type*} [AddCommGroup G] [DecidableEq G] (E : Finset (G × G)) : Finset G :=
  E.image (fun p => p.1 + p.2)

/-- Partial difference set `A -_E B := {a - b | (a, b) ∈ E}`. -/
def graphDiff {G : Type*} [AddCommGroup G] [DecidableEq G] (E : Finset (G × G)) : Finset G :=
  E.image (fun p => p.1 - p.2)

/-- A real number `c` is an admissible Kakeya sum-difference exponent (`teorth/optimizationproblems`
constant `3b`) if `|A -_E B| ≤ max(|A|, |B|, |A +_E B|)^c` for all finite `A, B ⊂ ℝ` and `E ⊆ A × B`. -/
def IsAdmissibleKakeyaExp (c : ℝ) : Prop :=
  ∀ (A B : Finset ℝ) (E : Finset (ℝ × ℝ)),
    E ⊆ A ×ˢ B →
    ((graphDiff E).card : ℝ) ≤
      (max (A.card : ℝ) (max (B.card : ℝ) ((graphSum E).card : ℝ))) ^ c

/-- The Kakeya sum-difference constant `C_3b = SD({0, 1, ∞}; -1)`: infimum of all admissible
exponents `c` for finite subsets of `ℝ`. -/
noncomputable def C_3b : ℝ :=
  sInf {c : ℝ | IsAdmissibleKakeyaExp c}

/-- Principal statement:
1. Universal all-abelian-groups symmetric weighted partial sum-difference inequality;
2. Universal all-abelian-groups unweighted Kakeya bound with exponent `618418847656 / 339624880701`;
3. Non-degeneracy (`BddBelow`, `1 ≤ C_3b`) and exact rational upper bound strictly improving
   both Pantano (`229318770171013 / 125937880980544`) and Du (`414 / 227`). -/
abbrev TargetStatement : Prop :=
  (∀ {G : Type} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (E : Finset (G × G)),
    E ⊆ A ×ˢ B →
    ((graphDiff E).card : ℝ) ≤
      (A.card : ℝ) ^ ((10025575483564 : ℝ) / 14603869870143) *
      (B.card : ℝ) ^ ((10025575483564 : ℝ) / 14603869870143) *
      ((graphSum E).card : ℝ) ^ ((6540859482080 : ℝ) / 14603869870143)) ∧
  (∀ {G : Type} [AddCommGroup G] [DecidableEq G] (A B : Finset G) (E : Finset (G × G)),
    E ⊆ A ×ˢ B →
    ((graphDiff E).card : ℝ) ≤
      (max (A.card : ℝ) (max (B.card : ℝ) ((graphSum E).card : ℝ))) ^ ((618418847656 : ℝ) / 339624880701)) ∧
  BddBelow {c : ℝ | IsAdmissibleKakeyaExp c} ∧
  (1 : ℝ) ≤ C_3b ∧
  C_3b ≤ (618418847656 : ℝ) / 339624880701 ∧
  C_3b < (229318770171013 : ℝ) / (125937880980544 : ℝ) ∧
  C_3b < (414 : ℝ) / 227

/-- Target theorem stating the upper bound on `C_3b`. -/
theorem c3b_kakeya_upper_bound : TargetStatement := by
  sorry

end C3bPalomar
