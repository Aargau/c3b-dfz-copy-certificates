module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import C3bPalomar

/-!
# Solution: End-to-End Formal Proof of `C_3b ≤ 618418847656 / 339624880701`

Proves `C3bPalomar.c3b_kakeya_upper_bound : TargetStatement` using only the
standard Lean axioms `[propext, Classical.choice, Quot.sound]` (`0 sorry`,
`0 native_decide`), valid over every abelian group `G` without torsion assumptions.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset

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

/-- Principal statement matching `Challenge.lean` verbatim. -/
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

/-- Weighted all-abelian-groups partial sum-difference inequality. -/
theorem c3b_weighted_all_groups {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((graphDiff E).card : ℝ) ≤
      (A.card : ℝ) ^ ((10025575483564 : ℝ) / 14603869870143) *
      (B.card : ℝ) ^ ((10025575483564 : ℝ) / 14603869870143) *
      ((graphSum E).card : ℝ) ^ ((6540859482080 : ℝ) / 14603869870143) := by
  by_cases hEne : E.Nonempty
  · let D := graphDiff E
    let S := graphSum E
    have hDne : D.Nonempty := hEne.image _
    have hSne : S.Nonempty := hEne.image _
    have hAne : A.Nonempty := by
      rcases hEne with ⟨p, hp⟩
      exact ⟨p.1, (Finset.mem_product.mp (hE hp)).1⟩
    have hBne : B.Nonempty := by
      rcases hEne with ⟨p, hp⟩
      exact ⟨p.2, (Finset.mem_product.mp (hE hp)).2⟩
    have hDpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDne.card_pos
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    -- Uniform distribution on D = graphDiff E, choosing one representative (X, Y) ∈ E per difference!
    let μ₀ : FinProb {d // d ∈ D} := FinProb.uniform D hDne
    let pick : {d // d ∈ D} → G × G := fun ω => (Finset.mem_image.mp ω.2).choose
    have hpick_mem : ∀ ω, pick ω ∈ E := fun ω => (Finset.mem_image.mp ω.2).choose_spec.1
    have hpick_diff : ∀ ω, (pick ω).1 - (pick ω).2 = ω.1 := fun ω => (Finset.mem_image.mp ω.2).choose_spec.2
    let X : {d // d ∈ D} → G := fun ω => (pick ω).1
    let Y : {d // d ∈ D} → G := fun ω => (pick ω).2
    have hdiff : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ → X ω₁ = X ω₂ := by
      intro ω₁ ω₂ _ _ hsub
      have heq : ω₁ = ω₂ := Subtype.ext (by rw [← hpick_diff ω₁, ← hpick_diff ω₂]; exact hsub)
      rw [heq]
    have hent := c3b_entropy_all_groups μ₀ X Y hdiff
    have hHD : FinProb.H μ₀ (fun ω => X ω - Y ω) = Real.log (D.card : ℝ) := by
      have hfn : (fun ω => X ω - Y ω) = Subtype.val := funext hpick_diff
      rw [hfn]
      exact FinProb.H_uniform_val D hDne
    have hHA : FinProb.H μ₀ X ≤ Real.log (A.card : ℝ) :=
      FinProb.H_le_log_card μ₀ X A fun ω _ => (Finset.mem_product.mp (hE (hpick_mem ω))).1
    have hHB : FinProb.H μ₀ Y ≤ Real.log (B.card : ℝ) :=
      FinProb.H_le_log_card μ₀ Y B fun ω _ => (Finset.mem_product.mp (hE (hpick_mem ω))).2
    have hHS : FinProb.H μ₀ (fun ω => X ω + Y ω) ≤ Real.log (S.card : ℝ) :=
      FinProb.H_le_log_card μ₀ (fun ω => X ω + Y ω) S fun ω _ =>
        Finset.mem_image.mpr ⟨pick ω, hpick_mem ω, rfl⟩
    have hlog : Real.log (D.card : ℝ) ≤
        Real.log (A.card : ℝ) * ((10025575483564 : ℝ) / 14603869870143) +
        Real.log (B.card : ℝ) * ((10025575483564 : ℝ) / 14603869870143) +
        Real.log (S.card : ℝ) * ((6540859482080 : ℝ) / 14603869870143) := by
      rw [hHD] at hent
      have h1 : (14603869870143 : ℝ) * Real.log (D.card : ℝ) ≤
          (10025575483564 : ℝ) * (Real.log (A.card : ℝ) + Real.log (B.card : ℝ)) +
          (6540859482080 : ℝ) * Real.log (S.card : ℝ) := by linarith
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hDpos, Real.exp_add, Real.exp_add,
        ← Real.rpow_def_of_pos hApos, ← Real.rpow_def_of_pos hBpos, ← Real.rpow_def_of_pos hSpos] at hexp
    exact hexp
  · have hE0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEne
    subst hE0
    simp only [graphDiff, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Unweighted all-abelian-groups Kakeya sum-difference bound. -/
theorem c3b_unweighted_all_groups {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (E : Finset (G × G)) (hE : E ⊆ A ×ˢ B) :
    ((graphDiff E).card : ℝ) ≤
      (max (A.card : ℝ) (max (B.card : ℝ) ((graphSum E).card : ℝ))) ^ ((618418847656 : ℝ) / 339624880701) := by
  let M : ℝ := max (A.card : ℝ) (max (B.card : ℝ) ((graphSum E).card : ℝ))
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  by_cases hEne : E.Nonempty
  · have hAne : A.Nonempty := by rcases hEne with ⟨p, hp⟩; exact ⟨p.1, (Finset.mem_product.mp (hE hp)).1⟩
    have hMpos : 0 < M := lt_of_lt_of_le (Nat.cast_pos.mpr hAne.card_pos) (le_max_left _ _)
    have hleA : (A.card : ℝ) ≤ M := le_max_left _ _
    have hleB : (B.card : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hleS : ((graphSum E).card : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 := c3b_weighted_all_groups A B E hE
    have hA_pow : (A.card : ℝ) ^ ((10025575483564 : ℝ) / 14603869870143) ≤
        M ^ ((10025575483564 : ℝ) / 14603869870143) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hleA (by norm_num)
    have hB_pow : (B.card : ℝ) ^ ((10025575483564 : ℝ) / 14603869870143) ≤
        M ^ ((10025575483564 : ℝ) / 14603869870143) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hleB (by norm_num)
    have hS_pow : ((graphSum E).card : ℝ) ^ ((6540859482080 : ℝ) / 14603869870143) ≤
        M ^ ((6540859482080 : ℝ) / 14603869870143) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hleS (by norm_num)
    have hprod :
        (A.card : ℝ) ^ ((10025575483564 : ℝ) / 14603869870143) *
        (B.card : ℝ) ^ ((10025575483564 : ℝ) / 14603869870143) *
        ((graphSum E).card : ℝ) ^ ((6540859482080 : ℝ) / 14603869870143) ≤
        M ^ ((10025575483564 : ℝ) / 14603869870143) *
        M ^ ((10025575483564 : ℝ) / 14603869870143) *
        M ^ ((6540859482080 : ℝ) / 14603869870143) := by
      gcongr
    have hexp_sum :
        ((10025575483564 : ℝ) / 14603869870143) +
        ((10025575483564 : ℝ) / 14603869870143) +
        ((6540859482080 : ℝ) / 14603869870143) =
        (618418847656 : ℝ) / 339624880701 := by norm_num
    rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos, hexp_sum] at hprod
    exact le_trans h1 hprod
  · have hE0 : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEne
    subst hE0
    simp only [graphDiff, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg hM0 _

private lemma one_le_of_admissible {c : ℝ} (hc : IsAdmissibleKakeyaExp c) : (1 : ℝ) ≤ c := by
  let A : Finset ℝ := {0, 1}
  let B : Finset ℝ := {0}
  let E : Finset (ℝ × ℝ) := {(0, 0), (1, 0)}
  have hE : E ⊆ A ×ˢ B := by
    intro p hp
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [A, B]
  have hspec := hc A B E hE
  have hA : A.card = 2 := by
    rw [Finset.card_pair]; norm_num
  have hB : B.card = 1 := Finset.card_singleton 0
  have hS : (graphSum E).card = 2 := by
    have heq : graphSum E = {0, 1} := by
      ext x; simp [graphSum, E]
    rw [heq, Finset.card_pair]; norm_num
  have hD : (graphDiff E).card = 2 := by
    have heq : graphDiff E = {0, 1} := by
      ext x; simp [graphDiff, E]
    rw [heq, Finset.card_pair]; norm_num
  rw [hA, hB, hS, hD] at hspec
  norm_num at hspec
  by_contra hlt
  push Not at hlt
  have hstrict : (2 : ℝ) ^ c < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  rw [Real.rpow_one] at hstrict
  linarith

/-- Main theorem establishing the complete `TargetStatement`. -/
theorem c3b_kakeya_upper_bound : TargetStatement := by
  have hadm : IsAdmissibleKakeyaExp ((618418847656 : ℝ) / 339624880701) :=
    fun A B E hE => c3b_unweighted_all_groups A B E hE
  have hbdd : BddBelow {c : ℝ | IsAdmissibleKakeyaExp c} :=
    ⟨1, fun c hc => one_le_of_admissible hc⟩
  have hne : ({c : ℝ | IsAdmissibleKakeyaExp c}).Nonempty :=
    ⟨(618418847656 : ℝ) / 339624880701, hadm⟩
  have h1le : (1 : ℝ) ≤ C_3b := le_csInf hne fun c hc => one_le_of_admissible hc
  have hle : C_3b ≤ (618418847656 : ℝ) / 339624880701 := csInf_le hbdd hadm
  refine ⟨fun A B E hE => c3b_weighted_all_groups A B E hE,
          fun A B E hE => c3b_unweighted_all_groups A B E hE,
          hbdd, h1le, hle, ?_, ?_⟩
  · exact lt_of_le_of_lt hle (by norm_num)
  · exact lt_of_le_of_lt hle (by norm_num)

end C3bPalomar
