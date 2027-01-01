module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite Discrete Shannon Entropy and Conditional Independent Copies

Self-contained library for finite probability spaces `FinProb Ω` using natural-log
entropy `H μ X = ∑ a, Real.negMulLog (mass μ X a)`, proving:
- Nonnegativity, cardinality upper bound `H μ X ≤ Real.log |S|`, uniform equality;
- Monotonicity `H μ (f ∘ X) ≤ H μ X` and support-injective invariance;
- Submodularity (nonnegativity of conditional mutual information `I(X; Y | Z) ≥ 0`);
- Exact conditional independent copy `condCopy μ Z : FinProb (Ω × Ω)` with marginal
  preservation, exact swap symmetry, agreement on `Z`, and zero CMI `I(F₁; G₂ | Z) = 0`.
-/

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace C3bPalomar

structure FinProb (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_eq_one : ∑ ω, p ω = 1

namespace FinProb

variable {Ω Ω₁ Ω₂ α β γ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

noncomputable def mass (μ : FinProb Ω) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => X ω = a), μ.p ω

noncomputable def H (μ : FinProb Ω) (X : Ω → α) : ℝ :=
  ∑ a ∈ Finset.univ.image X, Real.negMulLog (mass μ X a)

def SameLaw (μ₁ : FinProb Ω₁) (X₁ : Ω₁ → α) (μ₂ : FinProb Ω₂) (X₂ : Ω₂ → α) : Prop :=
  ∀ a : α, mass μ₁ X₁ a = mass μ₂ X₂ a

lemma mass_eq_sum_ite (μ : FinProb Ω) (X : Ω → α) (a : α) :
    mass μ X a = ∑ ω : Ω, if X ω = a then μ.p ω else 0 :=
  Finset.sum_filter _ _

lemma mass_nonneg (μ : FinProb Ω) (X : Ω → α) (a : α) : 0 ≤ mass μ X a :=
  Finset.sum_nonneg fun ω _ => μ.nonneg ω

lemma mass_eq_zero_of_forall (μ : FinProb Ω) (X : Ω → α) (a : α)
    (h : ∀ ω, X ω = a → μ.p ω = 0) : mass μ X a = 0 :=
  Finset.sum_eq_zero fun ω hω => h ω (Finset.mem_filter.mp hω).2

lemma mass_pos_iff (μ : FinProb Ω) (X : Ω → α) (a : α) :
    0 < mass μ X a ↔ ∃ ω, X ω = a ∧ 0 < μ.p ω := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hz : mass μ X a = 0 := mass_eq_zero_of_forall μ X a fun ω hω =>
      le_antisymm (hno ω hω) (μ.nonneg ω)
    linarith
  · rintro ⟨ω, rfl, hω⟩
    have hle : μ.p ω ≤ mass μ X (X ω) :=
      Finset.single_le_sum (fun ω' _ => μ.nonneg ω')
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩)
    linarith

lemma mass_le_one (μ : FinProb Ω) (X : Ω → α) (a : α) : mass μ X a ≤ 1 := by
  calc
    mass μ X a ≤ ∑ ω : Ω, μ.p ω :=
      Finset.sum_le_univ_sum_of_nonneg fun ω => μ.nonneg ω
    _ = 1 := μ.sum_eq_one

lemma sum_mass_eq_sum_filter (μ : FinProb Ω) (X : Ω → α) (S : Finset α) :
    ∑ a ∈ S, mass μ X a = ∑ ω ∈ Finset.univ.filter (fun ω => X ω ∈ S), μ.p ω := by
  unfold mass
  have h1 : ∀ a ∈ S,
      ∑ ω ∈ Finset.univ.filter (fun ω => X ω = a), μ.p ω =
      ∑ ω ∈ (Finset.univ.filter (fun ω => X ω ∈ S)).filter (fun ω => X ω = a), μ.p ω := by
    intro a ha
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ ha, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (fun ω hω => (Finset.mem_filter.mp hω).2) _

lemma sum_mass_eq_one_of_superset (μ : FinProb Ω) (X : Ω → α) (S : Finset α)
    (hS : ∀ ω, 0 < μ.p ω → X ω ∈ S) :
    ∑ a ∈ S, mass μ X a = 1 := by
  rw [sum_mass_eq_sum_filter]
  have h2 : ∑ ω ∈ Finset.univ.filter (fun ω => X ω ∈ S), μ.p ω = ∑ ω : Ω, μ.p ω := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro ω _ hnot
    by_contra hne
    have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne)
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hS ω hpos⟩)
  rw [h2, μ.sum_eq_one]

lemma H_eq_sum_of_superset (μ : FinProb Ω) (X : Ω → α) (S : Finset α)
    (hS : ∀ ω, 0 < μ.p ω → X ω ∈ S) :
    H μ X = ∑ a ∈ S, Real.negMulLog (mass μ X a) := by
  let U : Finset α := S ∪ Finset.univ.image X
  have hleft : H μ X = ∑ a ∈ U, Real.negMulLog (mass μ X a) := by
    unfold H
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro a _ hnot
    have hz : mass μ X a = 0 := mass_eq_zero_of_forall μ X a fun ω hω => by
      exfalso; exact hnot (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, hω⟩)
    rw [hz, Real.negMulLog_zero]
  have hright : ∑ a ∈ S, Real.negMulLog (mass μ X a) = ∑ a ∈ U, Real.negMulLog (mass μ X a) := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro a _ hnot
    have hz : mass μ X a = 0 := mass_eq_zero_of_forall μ X a fun ω hω => by
      by_contra hne
      have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne)
      exact hnot (hω ▸ hS ω hpos)
    rw [hz, Real.negMulLog_zero]
  rw [hleft, ← hright]

lemma H_eq_of_sameLaw {μ₁ : FinProb Ω₁} {X₁ : Ω₁ → α} {μ₂ : FinProb Ω₂} {X₂ : Ω₂ → α}
    (h : SameLaw μ₁ X₁ μ₂ X₂) : H μ₁ X₁ = H μ₂ X₂ := by
  let U : Finset α := Finset.univ.image X₁ ∪ Finset.univ.image X₂
  rw [H_eq_sum_of_superset μ₁ X₁ U (fun ω _ => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω)))]
  rw [H_eq_sum_of_superset μ₂ X₂ U (fun ω _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω)))]
  exact Finset.sum_congr rfl fun a _ => by rw [h a]

lemma sameLaw_comp {μ₁ : FinProb Ω₁} {X₁ : Ω₁ → α} {μ₂ : FinProb Ω₂} {X₂ : Ω₂ → α}
    (h : SameLaw μ₁ X₁ μ₂ X₂) (f : α → β) :
    SameLaw μ₁ (f ∘ X₁) μ₂ (f ∘ X₂) := by
  intro b
  let U : Finset α := (Finset.univ.image X₁ ∪ Finset.univ.image X₂).filter (fun a => f a = b)
  have h1 : mass μ₁ (f ∘ X₁) b = ∑ a ∈ U, mass μ₁ X₁ a := by
    rw [sum_mass_eq_sum_filter]
    unfold mass
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, U, Finset.mem_union,
      Finset.mem_image]
    exact ⟨fun hfb => ⟨Or.inl ⟨ω, rfl⟩, hfb⟩, fun h' => h'.2⟩
  have h2 : mass μ₂ (f ∘ X₂) b = ∑ a ∈ U, mass μ₂ X₂ a := by
    rw [sum_mass_eq_sum_filter]
    unfold mass
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, U, Finset.mem_union,
      Finset.mem_image]
    exact ⟨fun hfb => ⟨Or.inr ⟨ω, rfl⟩, hfb⟩, fun h' => h'.2⟩
  rw [h1, h2]
  exact Finset.sum_congr rfl fun a _ => h a

lemma H_nonneg (μ : FinProb Ω) (X : Ω → α) : 0 ≤ H μ X := by
  unfold H
  refine Finset.sum_nonneg fun a _ => ?_
  exact Real.negMulLog_nonneg (mass_nonneg μ X a) (mass_le_one μ X a)

lemma H_const (μ : FinProb Ω) (c : α) : H μ (fun _ => c) = 0 := by
  rw [H_eq_sum_of_superset μ (fun _ => c) {c} (fun _ _ => Finset.mem_singleton_self c)]
  simp only [Finset.sum_singleton]
  have hm : mass μ (fun _ => c) c = 1 := by
    unfold mass
    simp [μ.sum_eq_one]
  rw [hm, Real.negMulLog_one]

lemma mass_comp_eq_sum (μ : FinProb Ω) (X : Ω → α) (f : α → β) (b : β) :
    mass μ (f ∘ X) b = ∑ a ∈ (Finset.univ.image X).filter (fun a => f a = b), mass μ X a := by
  rw [sum_mass_eq_sum_filter]
  unfold mass
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_image]
  exact ⟨fun h => ⟨⟨ω, rfl⟩, h⟩, fun h => h.2⟩

lemma H_map_le (μ : FinProb Ω) (X : Ω → α) (f : α → β) : H μ (f ∘ X) ≤ H μ X := by
  let S := Finset.univ.image X
  let T := Finset.univ.image (f ∘ X)
  unfold H
  have hfiber : ∑ a ∈ S, Real.negMulLog (mass μ X a) =
      ∑ b ∈ T, ∑ a ∈ S.filter (fun a => f a = b), Real.negMulLog (mass μ X a) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨ω, _, rfl⟩
    exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩
  rw [show Finset.univ.image X = S from rfl, show Finset.univ.image (f ∘ X) = T from rfl, hfiber]
  refine Finset.sum_le_sum fun b _ => ?_
  have hsum : mass μ (f ∘ X) b = ∑ a ∈ S.filter (fun a => f a = b), mass μ X a :=
    mass_comp_eq_sum μ X f b
  rw [Real.negMulLog, hsum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [Real.negMulLog, neg_mul]
  by_cases hza : mass μ X a = 0
  · simp [hza]
  · have hpos_a : 0 < mass μ X a := lt_of_le_of_ne (mass_nonneg μ X a) (Ne.symm hza)
    have hle_b : mass μ X a ≤ ∑ a' ∈ S.filter (fun a' => f a' = b), mass μ X a' :=
      Finset.single_le_sum (fun a' _ => mass_nonneg μ X a') ha
    have hlog : Real.log (mass μ X a) ≤ Real.log (∑ a' ∈ S.filter (fun a' => f a' = b), mass μ X a') :=
      Real.log_le_log hpos_a hle_b
    nlinarith

lemma H_eq_of_supp_equiv (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β)
    (h1 : ∀ ω₁ ω₂, 0 < μ.p ω₁ → 0 < μ.p ω₂ → X ω₁ = X ω₂ → Y ω₁ = Y ω₂)
    (h2 : ∀ ω₁ ω₂, 0 < μ.p ω₁ → 0 < μ.p ω₂ → Y ω₁ = Y ω₂ → X ω₁ = X ω₂) :
    H μ X = H μ Y := by
  have hle1 : H μ Y ≤ H μ X := by
    by_cases hne : ∃ ω, 0 < μ.p ω
    · obtain ⟨ω₀, _⟩ := hne
      let f : α → β := fun a =>
        if h : ∃ ω, 0 < μ.p ω ∧ X ω = a then Y h.choose else Y ω₀
      have hsame : SameLaw μ Y μ (f ∘ X) := by
        intro b
        rw [mass_eq_sum_ite, mass_eq_sum_ite]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hp : μ.p ω = 0
        · simp [hp]
        · have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hp)
          have hex : ∃ ω', 0 < μ.p ω' ∧ X ω' = X ω := ⟨ω, hpos, rfl⟩
          have hfx : (f ∘ X) ω = Y ω := by
            simp only [Function.comp_apply, f, hex, ↓reduceDIte]
            exact h1 hex.choose ω hex.choose_spec.1 hpos hex.choose_spec.2
          rw [hfx]
      rw [H_eq_of_sameLaw hsame]
      exact H_map_le μ X f
    · push Not at hne
      have h0 : ∑ ω : Ω, μ.p ω = 0 := Finset.sum_eq_zero fun ω _ => le_antisymm (hne ω) (μ.nonneg ω)
      linarith [μ.sum_eq_one]
  have hle2 : H μ X ≤ H μ Y := by
    by_cases hne : ∃ ω, 0 < μ.p ω
    · obtain ⟨ω₀, _⟩ := hne
      let g : β → α := fun b =>
        if h : ∃ ω, 0 < μ.p ω ∧ Y ω = b then X h.choose else X ω₀
      have hsame : SameLaw μ X μ (g ∘ Y) := by
        intro a
        rw [mass_eq_sum_ite, mass_eq_sum_ite]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hp : μ.p ω = 0
        · simp [hp]
        · have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hp)
          have hex : ∃ ω', 0 < μ.p ω' ∧ Y ω' = Y ω := ⟨ω, hpos, rfl⟩
          have hgy : (g ∘ Y) ω = X ω := by
            simp only [Function.comp_apply, g, hex, ↓reduceDIte]
            exact h2 hex.choose ω hex.choose_spec.1 hpos hex.choose_spec.2
          rw [hgy]
      rw [H_eq_of_sameLaw hsame]
      exact H_map_le μ Y g
    · push Not at hne
      have h0 : ∑ ω : Ω, μ.p ω = 0 := Finset.sum_eq_zero fun ω _ => le_antisymm (hne ω) (μ.nonneg ω)
      linarith [μ.sum_eq_one]
  exact le_antisymm hle2 hle1

lemma H_le_log_card (μ : FinProb Ω) (X : Ω → α) (S : Finset α)
    (hS : ∀ ω, 0 < μ.p ω → X ω ∈ S) :
    H μ X ≤ Real.log (S.card : ℝ) := by
  have hsum1 : ∑ a ∈ S, mass μ X a = 1 := sum_mass_eq_one_of_superset μ X S hS
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum1
    norm_num at hsum1
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  rw [H_eq_sum_of_superset μ X S hS]
  have hdiff : ∑ a ∈ S, Real.negMulLog (mass μ X a) - Real.log (S.card : ℝ) ≤ 0 := by
    have hlog_sum : Real.log (S.card : ℝ) = ∑ a ∈ S, mass μ X a * Real.log (S.card : ℝ) := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    rw [hlog_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ a ∈ S,
        Real.negMulLog (mass μ X a) - mass μ X a * Real.log (S.card : ℝ) ≤
        (1 : ℝ) / (S.card : ℝ) - mass μ X a := by
      intro a _
      by_cases hz : mass μ X a = 0
      · rw [hz, Real.negMulLog_zero, zero_mul, sub_zero, sub_zero]
        exact div_nonneg zero_le_one (le_of_lt hcard_pos)
      · have hp : 0 < mass μ X a := lt_of_le_of_ne (mass_nonneg μ X a) (Ne.symm hz)
        have harg : 0 < 1 / ((S.card : ℝ) * mass μ X a) := by positivity
        have hineq := Real.log_le_sub_one_of_pos harg
        have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt hp)
        have hlhs : mass μ X a * Real.log (1 / ((S.card : ℝ) * mass μ X a)) =
            Real.negMulLog (mass μ X a) - mass μ X a * Real.log (S.card : ℝ) := by
          rw [Real.negMulLog, one_div, Real.log_inv, Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt hp)]
          ring
        have hrhs : mass μ X a * (1 / ((S.card : ℝ) * mass μ X a) - 1) =
            1 / (S.card : ℝ) - mass μ X a := by
          have h1 : mass μ X a * (1 / ((S.card : ℝ) * mass μ X a)) = 1 / (S.card : ℝ) := by
            rw [one_div, one_div, mul_inv, mul_comm (S.card : ℝ)⁻¹, ← mul_assoc,
                mul_inv_cancel₀ (ne_of_gt hp), one_mul]
          rw [mul_sub, mul_one, h1]
        linarith
    calc
      ∑ a ∈ S, (Real.negMulLog (mass μ X a) - mass μ X a * Real.log (S.card : ℝ))
          ≤ ∑ a ∈ S, ((1 : ℝ) / (S.card : ℝ) - mass μ X a) := Finset.sum_le_sum hterm
      _ = ∑ _a ∈ S, (1 : ℝ) / (S.card : ℝ) - ∑ a ∈ S, mass μ X a := Finset.sum_sub_distrib _ _
      _ = (S.card : ℝ) * (1 / (S.card : ℝ)) - 1 := by rw [Finset.sum_const, nsmul_eq_mul, hsum1]
      _ = 0 := by rw [one_div, mul_inv_cancel₀ (ne_of_gt hcard_pos), sub_self]
  linarith

noncomputable def uniform (S : Finset α) (hS : S.Nonempty) : FinProb {a // a ∈ S} where
  p := fun _ => (1 : ℝ) / (S.card : ℝ)
  nonneg := fun _ => by positivity
  sum_eq_one := by
    have hpos : (S.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hS.card_pos)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hpos

lemma H_uniform_val (S : Finset α) (hS : S.Nonempty) :
    H (uniform S hS) Subtype.val = Real.log (S.card : ℝ) := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [H_eq_sum_of_superset (uniform S hS) Subtype.val S (fun ω _ => ω.2)]
  have hm : ∀ a ∈ S, mass (uniform S hS) Subtype.val a = 1 / (S.card : ℝ) := by
    intro a ha
    unfold mass uniform
    have hfilt : Finset.univ.filter (fun ω : {x // x ∈ S} => ω.1 = a) = {⟨a, ha⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.mk.injEq]
    rw [hfilt, Finset.sum_singleton]
  calc
    ∑ a ∈ S, Real.negMulLog (mass (uniform S hS) Subtype.val a)
        = ∑ _a ∈ S, Real.negMulLog (1 / (S.card : ℝ)) := Finset.sum_congr rfl fun a ha => by rw [hm a ha]
    _ = (S.card : ℝ) * Real.negMulLog (1 / (S.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = Real.log (S.card : ℝ) := by
        rw [Real.negMulLog, one_div, Real.log_inv]
        calc
          (S.card : ℝ) * (-(S.card : ℝ)⁻¹ * -Real.log (S.card : ℝ))
              = ((S.card : ℝ) * (S.card : ℝ)⁻¹) * Real.log (S.card : ℝ) := by ring
          _ = Real.log (S.card : ℝ) := by rw [mul_inv_cancel₀ (ne_of_gt hpos), one_mul]

lemma mass_pair_sum_left (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a ∈ Finset.univ.image X, mass μ (fun ω => (X ω, Y ω)) (a, b) = mass μ Y b := by
  unfold mass
  refine (Finset.sum_congr rfl ?_).trans
    (Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω)) _)
  intro a _
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω; simp [Prod.mk.injEq, and_comm]

lemma mass_pair_sum_right (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b ∈ Finset.univ.image Y, mass μ (fun ω => (X ω, Y ω)) (a, b) = mass μ X a := by
  unfold mass
  refine (Finset.sum_congr rfl ?_).trans
    (Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω)) _)
  intro b _
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω; simp [Prod.mk.injEq]

lemma H_submod (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    H μ Z + H μ (fun ω => ((X ω, Y ω), Z ω)) ≤
      H μ (fun ω => (X ω, Z ω)) + H μ (fun ω => (Y ω, Z ω)) := by
  let SX := Finset.univ.image X
  let SY := Finset.univ.image Y
  let SZ := Finset.univ.image Z
  let pXYZ : α × β × γ → ℝ := fun t => mass μ (fun ω => ((X ω, Y ω), Z ω)) ((t.1, t.2.1), t.2.2)
  let pXZ : α × γ → ℝ := fun t => mass μ (fun ω => (X ω, Z ω)) t
  let pYZ : β × γ → ℝ := fun t => mass μ (fun ω => (Y ω, Z ω)) t
  let pZ : γ → ℝ := fun z => mass μ Z z
  have hsum_y : ∀ x z, ∑ y ∈ SY, pXYZ (x, y, z) = pXZ (x, z) := by
    intro x z
    dsimp only [pXYZ, pXZ]
    unfold mass
    refine (Finset.sum_congr rfl ?_).trans
      (Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω)) _)
    intro y _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω; simp [Prod.mk.injEq]; tauto
  have hsum_x : ∀ y z, ∑ x ∈ SX, pXYZ (x, y, z) = pYZ (y, z) := by
    intro y z
    dsimp only [pXYZ, pYZ]
    unfold mass
    refine (Finset.sum_congr rfl ?_).trans
      (Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω)) _)
    intro x _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω; simp [Prod.mk.injEq]; tauto
  have hsum_xz : ∀ z, ∑ x ∈ SX, pXZ (x, z) = pZ z := fun z => mass_pair_sum_left μ X Z z
  have hsum_yz : ∀ z, ∑ y ∈ SY, pYZ (y, z) = pZ z := fun z => mass_pair_sum_left μ Y Z z
  -- Express each of the four entropies as a triple sum over SZ × SX × SY!
  have hH_Z : H μ Z = ∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY, -(pXYZ (x, y, z) * Real.log (pZ z)) := by
    rw [H_eq_sum_of_superset μ Z SZ (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
    refine Finset.sum_congr rfl fun z _ => ?_
    calc
      Real.negMulLog (pZ z) = -(pZ z * Real.log (pZ z)) := by rw [Real.negMulLog, neg_mul]
      _ = -((∑ x ∈ SX, ∑ y ∈ SY, pXYZ (x, y, z)) * Real.log (pZ z)) := by
          congr 2; rw [← hsum_xz z]; exact Finset.sum_congr rfl fun x _ => (hsum_y x z).symm
      _ = ∑ x ∈ SX, ∑ y ∈ SY, -(pXYZ (x, y, z) * Real.log (pZ z)) := by
          simp [Finset.sum_mul, Finset.sum_neg_distrib]
  have hH_XZ : H μ (fun ω => (X ω, Z ω)) = ∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY, -(pXYZ (x, y, z) * Real.log (pXZ (x, z))) := by
    rw [H_eq_sum_of_superset μ (fun ω => (X ω, Z ω)) (SX ×ˢ SZ) (fun ω _ =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω), Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩)]
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    calc
      Real.negMulLog (pXZ (x, z)) = -(pXZ (x, z) * Real.log (pXZ (x, z))) := by rw [Real.negMulLog, neg_mul]
      _ = -((∑ y ∈ SY, pXYZ (x, y, z)) * Real.log (pXZ (x, z))) := by rw [hsum_y x z]
      _ = ∑ y ∈ SY, -(pXYZ (x, y, z) * Real.log (pXZ (x, z))) := by
          simp [Finset.sum_mul, Finset.sum_neg_distrib]
  have hH_YZ : H μ (fun ω => (Y ω, Z ω)) = ∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY, -(pXYZ (x, y, z) * Real.log (pYZ (y, z))) := by
    rw [H_eq_sum_of_superset μ (fun ω => (Y ω, Z ω)) (SY ×ˢ SZ) (fun ω _ =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω), Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩)]
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc
      Real.negMulLog (pYZ (y, z)) = -(pYZ (y, z) * Real.log (pYZ (y, z))) := by rw [Real.negMulLog, neg_mul]
      _ = -((∑ x ∈ SX, pXYZ (x, y, z)) * Real.log (pYZ (y, z))) := by rw [hsum_x y z]
      _ = ∑ x ∈ SX, -(pXYZ (x, y, z) * Real.log (pYZ (y, z))) := by
          simp [Finset.sum_mul, Finset.sum_neg_distrib]
  have hH_XYZ : H μ (fun ω => ((X ω, Y ω), Z ω)) =
      ∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY, -(pXYZ (x, y, z) * Real.log (pXYZ (x, y, z))) := by
    rw [H_eq_sum_of_superset μ (fun ω => ((X ω, Y ω), Z ω)) ((SX ×ˢ SY) ×ˢ SZ) (fun ω _ =>
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω),
        Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩, Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩)]
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [Real.negMulLog, neg_mul]
  -- Now bound termwise by Gibbs: pXYZ * log((pXZ * pYZ)/(pZ * pXYZ)) ≤ pXZ * pYZ / pZ - pXYZ!
  have hgibbs : H μ Z + H μ (fun ω => ((X ω, Y ω), Z ω)) -
      (H μ (fun ω => (X ω, Z ω)) + H μ (fun ω => (Y ω, Z ω))) ≤ 0 := by
    rw [hH_Z, hH_XYZ, hH_XZ, hH_YZ]
    have hcomb :
        (∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY, -(pXYZ (x, y, z) * Real.log (pZ z))) +
        (∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY, -(pXYZ (x, y, z) * Real.log (pXYZ (x, y, z)))) -
        ((∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY, -(pXYZ (x, y, z) * Real.log (pXZ (x, z)))) +
         (∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY, -(pXYZ (x, y, z) * Real.log (pYZ (y, z))))) =
        ∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY,
          (pXYZ (x, y, z) * Real.log (pXZ (x, z)) + pXYZ (x, y, z) * Real.log (pYZ (y, z)) -
           pXYZ (x, y, z) * Real.log (pZ z) - pXYZ (x, y, z) * Real.log (pXYZ (x, y, z))) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hcomb]
    have hterm : ∀ z ∈ SZ, ∀ x ∈ SX, ∀ y ∈ SY,
        pXYZ (x, y, z) * Real.log (pXZ (x, z)) + pXYZ (x, y, z) * Real.log (pYZ (y, z)) -
        pXYZ (x, y, z) * Real.log (pZ z) - pXYZ (x, y, z) * Real.log (pXYZ (x, y, z)) ≤
        (if pZ z = 0 then 0 else pXZ (x, z) * pYZ (y, z) / pZ z) - pXYZ (x, y, z) := by
      intro z _ x hx y hy
      by_cases h0 : pXYZ (x, y, z) = 0
      · rw [h0]
        simp only [zero_mul, sub_zero, add_zero]
        split_ifs with hz0
        · rfl
        · have hpz : 0 < pZ z := lt_of_le_of_ne (mass_nonneg μ Z z) (Ne.symm hz0)
          exact div_nonneg (mul_nonneg (mass_nonneg _ _ _) (mass_nonneg _ _ _)) (le_of_lt hpz)
      · have hp_xyz : 0 < pXYZ (x, y, z) := lt_of_le_of_ne (mass_nonneg _ _ _) (Ne.symm h0)
        have hp_xz : 0 < pXZ (x, z) := by
          rw [← hsum_y x z]
          exact lt_of_lt_of_le hp_xyz (Finset.single_le_sum (f := fun y' => pXYZ (x, y', z)) (fun y' _ => mass_nonneg _ _ _) hy)
        have hp_yz : 0 < pYZ (y, z) := by
          rw [← hsum_x y z]
          exact lt_of_lt_of_le hp_xyz (Finset.single_le_sum (f := fun x' => pXYZ (x', y, z)) (fun x' _ => mass_nonneg _ _ _) hx)
        have hp_z : 0 < pZ z := by
          rw [← hsum_xz z]
          exact lt_of_lt_of_le hp_xz (Finset.single_le_sum (f := fun x' => pXZ (x', z)) (fun x' _ => mass_nonneg _ _ _) hx)
        simp only [ne_of_gt hp_z, ↓reduceIte]
        have harg : 0 < (pXZ (x, z) * pYZ (y, z)) / (pZ z * pXYZ (x, y, z)) := by positivity
        have hineq := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos harg) (le_of_lt hp_xyz)
        have hlhs : pXYZ (x, y, z) * Real.log ((pXZ (x, z) * pYZ (y, z)) / (pZ z * pXYZ (x, y, z))) =
            pXYZ (x, y, z) * Real.log (pXZ (x, z)) + pXYZ (x, y, z) * Real.log (pYZ (y, z)) -
            pXYZ (x, y, z) * Real.log (pZ z) - pXYZ (x, y, z) * Real.log (pXYZ (x, y, z)) := by
          rw [Real.log_div (ne_of_gt (mul_pos hp_xz hp_yz)) (ne_of_gt (mul_pos hp_z hp_xyz)),
              Real.log_mul (ne_of_gt hp_xz) (ne_of_gt hp_yz),
              Real.log_mul (ne_of_gt hp_z) (ne_of_gt hp_xyz)]
          ring
        have hrhs : pXYZ (x, y, z) * ((pXZ (x, z) * pYZ (y, z)) / (pZ z * pXYZ (x, y, z)) - 1) =
            pXZ (x, z) * pYZ (y, z) / pZ z - pXYZ (x, y, z) := by
          have h1 : pXYZ (x, y, z) * ((pXZ (x, z) * pYZ (y, z)) / (pZ z * pXYZ (x, y, z))) =
              pXZ (x, z) * pYZ (y, z) / pZ z := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm (pZ z)⁻¹]
            calc
              pXYZ (x, y, z) * (pXZ (x, z) * pYZ (y, z) * ((pXYZ (x, y, z))⁻¹ * (pZ z)⁻¹))
                  = (pXYZ (x, y, z) * (pXYZ (x, y, z))⁻¹) * (pXZ (x, z) * pYZ (y, z) * (pZ z)⁻¹) := by ring
              _ = pXZ (x, z) * pYZ (y, z) * (pZ z)⁻¹ := by rw [mul_inv_cancel₀ (ne_of_gt hp_xyz), one_mul]
          rw [mul_sub, mul_one, h1]
        linarith
    have hstep :
        ∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY,
          (pXYZ (x, y, z) * Real.log (pXZ (x, z)) + pXYZ (x, y, z) * Real.log (pYZ (y, z)) -
           pXYZ (x, y, z) * Real.log (pZ z) - pXYZ (x, y, z) * Real.log (pXYZ (x, y, z))) ≤
        ∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY,
          ((if pZ z = 0 then 0 else pXZ (x, z) * pYZ (y, z) / pZ z) - pXYZ (x, y, z)) :=
      Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm z hz x hx y hy
    have hrhs_zero :
        ∑ z ∈ SZ, ∑ x ∈ SX, ∑ y ∈ SY,
          ((if pZ z = 0 then 0 else pXZ (x, z) * pYZ (y, z) / pZ z) - pXYZ (x, y, z)) = 0 := by
      have h1 : ∀ z ∈ SZ,
          ∑ x ∈ SX, ∑ y ∈ SY, ((if pZ z = 0 then 0 else pXZ (x, z) * pYZ (y, z) / pZ z) - pXYZ (x, y, z)) = 0 := by
        intro z _
        simp only [Finset.sum_sub_distrib]
        have h_xyz_sum : ∑ x ∈ SX, ∑ y ∈ SY, pXYZ (x, y, z) = pZ z := by
          rw [← hsum_xz z]; exact Finset.sum_congr rfl fun x _ => hsum_y x z
        rw [h_xyz_sum]
        by_cases hz0 : pZ z = 0
        · simp [hz0]
        · simp only [hz0, ↓reduceIte]
          have hfact : ∑ x ∈ SX, ∑ y ∈ SY, pXZ (x, z) * pYZ (y, z) / pZ z =
              (∑ x ∈ SX, pXZ (x, z)) * (∑ y ∈ SY, pYZ (y, z)) / pZ z := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [hfact, hsum_xz z, hsum_yz z, mul_div_cancel_right₀ _ hz0, sub_self]
      exact Finset.sum_eq_zero h1
    linarith
  linarith

/-! ## Conditional Independent Copy `condCopy μ Z` -/

noncomputable def condCopy (μ : FinProb Ω) (Z : Ω → γ) : FinProb (Ω × Ω) where
  p := fun q => if Z q.1 = Z q.2 ∧ 0 < mass μ Z (Z q.1) then μ.p q.1 * μ.p q.2 / mass μ Z (Z q.1) else 0
  nonneg := fun q => by
    split_ifs with h
    · exact div_nonneg (mul_nonneg (μ.nonneg _) (μ.nonneg _)) (le_of_lt h.2)
    · exact le_refl 0
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ω₁ : Ω,
        ∑ ω₂ : Ω, (if Z ω₁ = Z ω₂ ∧ 0 < mass μ Z (Z ω₁) then μ.p ω₁ * μ.p ω₂ / mass μ Z (Z ω₁) else 0) = μ.p ω₁ := by
      intro ω₁
      by_cases hp : μ.p ω₁ = 0
      · rw [hp]
        refine Finset.sum_eq_zero fun ω₂ _ => ?_
        split_ifs <;> simp
      · have hpos1 : 0 < μ.p ω₁ := lt_of_le_of_ne (μ.nonneg ω₁) (Ne.symm hp)
        have hposZ : 0 < mass μ Z (Z ω₁) := (mass_pos_iff μ Z (Z ω₁)).mpr ⟨ω₁, rfl, hpos1⟩
        have hfilt : ∑ ω₂ : Ω, (if Z ω₁ = Z ω₂ ∧ 0 < mass μ Z (Z ω₁) then μ.p ω₁ * μ.p ω₂ / mass μ Z (Z ω₁) else 0) =
            (μ.p ω₁ / mass μ Z (Z ω₁)) * ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ => Z ω₂ = Z ω₁), μ.p ω₂ := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω₂ _ => ?_
          by_cases heq : Z ω₂ = Z ω₁
          · simp only [heq, hposZ, and_self, ↓reduceIte]; ring
          · have hne : ¬(Z ω₁ = Z ω₂ ∧ 0 < mass μ Z (Z ω₁)) := fun h => heq h.1.symm
            simp only [hne, heq, ↓reduceIte]
        rw [hfilt]
        change (μ.p ω₁ / mass μ Z (Z ω₁)) * mass μ Z (Z ω₁) = μ.p ω₁
        exact div_mul_cancel₀ _ (ne_of_gt hposZ)
    simp_rw [hinner]
    exact μ.sum_eq_one

lemma condCopy_pos_iff (μ : FinProb Ω) (Z : Ω → γ) (ω₁ ω₂ : Ω) :
    0 < (condCopy μ Z).p (ω₁, ω₂) ↔ Z ω₁ = Z ω₂ ∧ 0 < μ.p ω₁ ∧ 0 < μ.p ω₂ := by
  unfold condCopy
  simp only
  constructor
  · intro h
    split_ifs at h with hc
    · have hnum : 0 < μ.p ω₁ * μ.p ω₂ := (div_pos_iff_of_pos_right hc.2).mp h
      have h1 : 0 < μ.p ω₁ := by
        by_contra hle; push Not at hle
        have h0 : μ.p ω₁ = 0 := le_antisymm hle (μ.nonneg ω₁)
        rw [h0, zero_mul] at hnum; exact lt_irrefl 0 hnum
      have h2 : 0 < μ.p ω₂ := by
        by_contra hle; push Not at hle
        have h0 : μ.p ω₂ = 0 := le_antisymm hle (μ.nonneg ω₂)
        rw [h0, mul_zero] at hnum; exact lt_irrefl 0 hnum
      exact ⟨hc.1, h1, h2⟩
    · exact absurd h (lt_irrefl 0)
  · rintro ⟨heq, h1, h2⟩
    have hz : 0 < mass μ Z (Z ω₁) := (mass_pos_iff μ Z (Z ω₁)).mpr ⟨ω₁, rfl, h1⟩
    simp only [← heq, true_and, hz, ↓reduceIte]
    exact div_pos (mul_pos h1 h2) hz

lemma condCopy_fst_sameLaw (μ : FinProb Ω) (Z : Ω → γ) :
    SameLaw (condCopy μ Z) Prod.fst μ id := by
  intro ω₁
  rw [mass_eq_sum_ite, mass_eq_sum_ite]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a : Ω,
      ∑ b : Ω, (if a = ω₁ then (condCopy μ Z).p (a, b) else 0) =
      if a = ω₁ then μ.p ω₁ else 0 := by
    intro a
    by_cases ha : a = ω₁
    · subst ha
      simp only [ite_true]
      by_cases hp : μ.p a = 0
      · refine (Finset.sum_eq_zero fun b _ => ?_).trans hp.symm
        unfold condCopy; simp only; split_ifs <;> simp [hp]
      · have hpos1 : 0 < μ.p a := lt_of_le_of_ne (μ.nonneg a) (Ne.symm hp)
        have hposZ : 0 < mass μ Z (Z a) := (mass_pos_iff μ Z (Z a)).mpr ⟨a, rfl, hpos1⟩
        have hfilt : ∑ b : Ω, (condCopy μ Z).p (a, b) =
            (μ.p a / mass μ Z (Z a)) * ∑ b ∈ Finset.univ.filter (fun b => Z b = Z a), μ.p b := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          unfold condCopy; simp only
          by_cases heq : Z b = Z a
          · simp only [heq, hposZ, and_self, ↓reduceIte]; ring
          · have hne : ¬(Z a = Z b ∧ 0 < mass μ Z (Z a)) := fun h => heq h.1.symm
            simp only [hne, heq, ↓reduceIte]
        rw [hfilt]
        change (μ.p a / mass μ Z (Z a)) * mass μ Z (Z a) = μ.p a
        exact div_mul_cancel₀ _ (ne_of_gt hposZ)
    · simp [ha]
  simp_rw [h1]
  simp [Finset.sum_ite_eq']

lemma condCopy_swap_sameLaw (μ : FinProb Ω) (Z : Ω → γ) :
    SameLaw (condCopy μ Z) Prod.swap (condCopy μ Z) id := by
  intro ⟨ω₁, ω₂⟩
  rw [mass_eq_sum_ite, mass_eq_sum_ite]
  have hL : ∑ q : Ω × Ω, @ite ℝ (Prod.swap q = (ω₁, ω₂)) (Classical.propDecidable _) ((condCopy μ Z).p q) 0 =
      (condCopy μ Z).p (ω₂, ω₁) := by
    have hcongr : ∀ q : Ω × Ω,
        @ite ℝ (Prod.swap q = (ω₁, ω₂)) (Classical.propDecidable _) ((condCopy μ Z).p q) 0 =
        if q = (ω₂, ω₁) then (condCopy μ Z).p q else 0 := fun ⟨a, b⟩ => by
      by_cases h : (b, a) = (ω₁, ω₂)
      · have h2 : (a, b) = (ω₂, ω₁) := by simp [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
        simp [Prod.swap, h, h2]
      · have h2 : ¬((a, b) = (ω₂, ω₁)) := fun h2 => h (by simp [Prod.mk.injEq] at h2 ⊢; exact ⟨h2.2, h2.1⟩)
        simp [Prod.swap, h, h2]
    simp_rw [hcongr]
    simp
  have hR : ∑ q : Ω × Ω, @ite ℝ (id q = (ω₁, ω₂)) (Classical.propDecidable _) ((condCopy μ Z).p q) 0 =
      (condCopy μ Z).p (ω₁, ω₂) := by
    rw [Finset.sum_eq_single (ω₁, ω₂)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine hL.trans (Eq.trans ?_ hR.symm)
  unfold condCopy; simp only
  by_cases heq : Z ω₂ = Z ω₁
  · rw [heq]
    split_ifs <;> ring
  · have hne1 : ¬(Z ω₂ = Z ω₁ ∧ 0 < mass μ Z (Z ω₂)) := fun h => heq h.1
    have hne2 : ¬(Z ω₁ = Z ω₂ ∧ 0 < mass μ Z (Z ω₁)) := fun h => heq h.1.symm
    simp only [hne1, hne2, ↓reduceIte]

lemma condCopy_snd_sameLaw (μ : FinProb Ω) (Z : Ω → γ) :
    SameLaw (condCopy μ Z) Prod.snd μ id := by
  have h1 : SameLaw (condCopy μ Z) (Prod.fst ∘ Prod.swap) (condCopy μ Z) Prod.fst :=
    sameLaw_comp (condCopy_swap_sameLaw μ Z) Prod.fst
  intro ω
  exact (h1 ω).trans (condCopy_fst_sameLaw μ Z ω)

lemma condCopy_mass_factor (μ : FinProb Ω) (Z : Ω → γ) (F : Ω → α) (G : Ω → β)
    (a : α) (b : β) (z : γ) :
    mass (condCopy μ Z) (fun q => ((F q.1, G q.2), Z q.1)) ((a, b), z) =
      if 0 < mass μ Z z then
        mass μ (fun ω => (F ω, Z ω)) (a, z) * mass μ (fun ω => (G ω, Z ω)) (b, z) / mass μ Z z
      else 0 := by
  rw [mass_eq_sum_ite, Fintype.sum_prod_type]
  by_cases hz : 0 < mass μ Z z
  · simp only [hz, ↓reduceIte]
    have hstep : ∀ ω₁ : Ω,
        ∑ ω₂ : Ω, @ite ℝ (((F ω₁, G ω₂), Z ω₁) = ((a, b), z)) (Classical.propDecidable _) ((condCopy μ Z).p (ω₁, ω₂)) 0 =
        @ite ℝ ((F ω₁, Z ω₁) = (a, z)) (Classical.propDecidable _) (μ.p ω₁) 0 *
          (∑ ω₂ : Ω, @ite ℝ ((G ω₂, Z ω₂) = (b, z)) (Classical.propDecidable _) (μ.p ω₂) 0) / mass μ Z z := by
      intro ω₁
      by_cases h1 : (F ω₁, Z ω₁) = (a, z)
      · simp only [h1, ↓reduceIte]
        have hF : F ω₁ = a := (Prod.mk.inj h1).1
        have hZ : Z ω₁ = z := (Prod.mk.inj h1).2
        rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω₂ _ => ?_
        unfold condCopy; simp only [hF, hZ, Prod.mk.injEq, true_and, and_true, div_eq_mul_inv]
        by_cases hG : G ω₂ = b
        · simp only [hG, ↓reduceIte, true_and]
          by_cases hZ2 : Z ω₂ = z
          · simp only [hZ2, hz, and_self, ↓reduceIte]
          · have hne : ¬(z = Z ω₂ ∧ 0 < mass μ Z z) := fun h => hZ2 h.1.symm
            simp only [hne, hZ2, ↓reduceIte, mul_zero, zero_mul]
        · simp only [hG, false_and, ↓reduceIte, mul_zero, zero_mul]
      · simp only [h1, ↓reduceIte, zero_mul, zero_div]
        refine Finset.sum_eq_zero fun ω₂ _ => ?_
        have hne : ¬(((F ω₁, G ω₂), Z ω₁) = ((a, b), z)) := by
          intro heq; apply h1
          simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.1.1, heq.2⟩
        simp only [hne, ↓reduceIte]
    refine (Finset.sum_congr rfl fun ω₁ _ => hstep ω₁).trans ?_
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← mass_eq_sum_ite, ← mass_eq_sum_ite]
  · simp only [hz, ↓reduceIte]
    refine Finset.sum_eq_zero fun ω₁ _ => Finset.sum_eq_zero fun ω₂ _ => ?_
    split_ifs with heq
    · have hZ : Z ω₁ = z := (Prod.mk.inj heq).2
      unfold condCopy; simp only [hZ, hz, and_false, ↓reduceIte]
    · rfl

lemma condCopy_cmi_zero (μ : FinProb Ω) (Z : Ω → γ) (F : Ω → α) (G : Ω → β) :
    H (condCopy μ Z) (fun q => (F q.1, Z q.1)) +
    H (condCopy μ Z) (fun q => (G q.2, Z q.1)) -
    H (condCopy μ Z) (fun q => Z q.1) -
    H (condCopy μ Z) (fun q => ((F q.1, G q.2), Z q.1)) = 0 := by
  let SX := Finset.univ.image F
  let SY := Finset.univ.image G
  let SZ := Finset.univ.image Z
  let pF := fun t : α × γ => mass μ (fun ω => (F ω, Z ω)) t
  let pG := fun t : β × γ => mass μ (fun ω => (G ω, Z ω)) t
  let pZ := fun z : γ => mass μ Z z
  -- First rewrite first three entropies directly to μ!
  have h1 : H (condCopy μ Z) (fun q => (F q.1, Z q.1)) = H μ (fun ω => (F ω, Z ω)) :=
    H_eq_of_sameLaw (sameLaw_comp (condCopy_fst_sameLaw μ Z) (fun ω => (F ω, Z ω)))
  have h2 : H (condCopy μ Z) (fun q => (G q.2, Z q.1)) = H μ (fun ω => (G ω, Z ω)) := by
    have hgz : H (condCopy μ Z) (fun q => (G q.2, Z q.1)) = H (condCopy μ Z) (fun q => (G q.2, Z q.2)) := by
      refine H_eq_of_supp_equiv _ _ _ ?_ ?_
      · intro q₁ q₂ hq₁ hq₂ heq
        have hz1 := ((condCopy_pos_iff μ Z q₁.1 q₁.2).mp hq₁).1
        have hz2 := ((condCopy_pos_iff μ Z q₂.1 q₂.2).mp hq₂).1
        simpa [hz1, hz2] using heq
      · intro q₁ q₂ hq₁ hq₂ heq
        have hz1 := ((condCopy_pos_iff μ Z q₁.1 q₁.2).mp hq₁).1
        have hz2 := ((condCopy_pos_iff μ Z q₂.1 q₂.2).mp hq₂).1
        simpa [hz1, hz2] using heq
    rw [hgz]
    exact H_eq_of_sameLaw (sameLaw_comp (condCopy_snd_sameLaw μ Z) (fun ω => (G ω, Z ω)))
  have h3 : H (condCopy μ Z) (fun q => Z q.1) = H μ Z :=
    H_eq_of_sameLaw (sameLaw_comp (condCopy_fst_sameLaw μ Z) Z)
  rw [h1, h2, h3]
  -- Expand H (condCopy μ Z) ((F q.1, G q.2), Z q.1) directly using condCopy_mass_factor!
  have h4 : H (condCopy μ Z) (fun q => ((F q.1, G q.2), Z q.1)) =
      ∑ z ∈ SZ, ∑ a ∈ SX, ∑ b ∈ SY,
        Real.negMulLog (if 0 < pZ z then pF (a, z) * pG (b, z) / pZ z else 0) := by
    rw [H_eq_sum_of_superset (condCopy μ Z) (fun q => ((F q.1, G q.2), Z q.1)) ((SX ×ˢ SY) ×ˢ SZ) (fun q _ =>
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)]
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [condCopy_mass_factor]
  have hsumF : ∀ z, ∑ a ∈ SX, pF (a, z) = pZ z := fun z => mass_pair_sum_left μ F Z z
  have hsumG : ∀ z, ∑ b ∈ SY, pG (b, z) = pZ z := fun z => mass_pair_sum_left μ G Z z
  have h4_split :
      ∑ z ∈ SZ, ∑ a ∈ SX, ∑ b ∈ SY, Real.negMulLog (if 0 < pZ z then pF (a, z) * pG (b, z) / pZ z else 0) =
      (∑ z ∈ SZ, ∑ a ∈ SX, Real.negMulLog (pF (a, z))) +
      (∑ z ∈ SZ, ∑ b ∈ SY, Real.negMulLog (pG (b, z))) -
      ∑ z ∈ SZ, Real.negMulLog (pZ z) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : 0 < pZ z
    · simp only [hz, ↓reduceIte]
      have hterm : ∀ a ∈ SX, ∀ b ∈ SY,
          Real.negMulLog (pF (a, z) * pG (b, z) / pZ z) =
          (pG (b, z) / pZ z) * Real.negMulLog (pF (a, z)) +
          (pF (a, z) / pZ z) * Real.negMulLog (pG (b, z)) -
          (pF (a, z) * pG (b, z) / pZ z) * (-Real.log (pZ z)) := by
        intro a _ b _
        by_cases ha : pF (a, z) = 0
        · simp [ha, Real.negMulLog_zero]
        · by_cases hb : pG (b, z) = 0
          · simp [hb, Real.negMulLog_zero]
          · have hpa : 0 < pF (a, z) := lt_of_le_of_ne (mass_nonneg _ _ _) (Ne.symm ha)
            have hpb : 0 < pG (b, z) := lt_of_le_of_ne (mass_nonneg _ _ _) (Ne.symm hb)
            rw [Real.negMulLog, Real.negMulLog, Real.negMulLog]
            rw [Real.log_div (ne_of_gt (mul_pos hpa hpb)) (ne_of_gt hz),
                Real.log_mul (ne_of_gt hpa) (ne_of_gt hpb)]
            ring
      have hS1 : ∑ a ∈ SX, ∑ b ∈ SY, Real.negMulLog (pF (a, z) * pG (b, z) / pZ z) =
          ∑ a ∈ SX, ∑ b ∈ SY,
            ((pG (b, z) / pZ z) * Real.negMulLog (pF (a, z)) +
             (pF (a, z) / pZ z) * Real.negMulLog (pG (b, z)) -
             (pF (a, z) * pG (b, z) / pZ z) * (-Real.log (pZ z))) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb
      rw [hS1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ a ∈ SX, ∑ b ∈ SY, (pG (b, z) / pZ z) * Real.negMulLog (pF (a, z)) =
          ∑ a ∈ SX, Real.negMulLog (pF (a, z)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Finset.sum_mul, hsumG z, mul_inv_cancel₀ (ne_of_gt hz), one_mul]
      have hB : ∑ a ∈ SX, ∑ b ∈ SY, (pF (a, z) / pZ z) * Real.negMulLog (pG (b, z)) =
          ∑ b ∈ SY, Real.negMulLog (pG (b, z)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Finset.sum_mul, hsumF z, mul_inv_cancel₀ (ne_of_gt hz), one_mul]
      have hC : ∑ a ∈ SX, ∑ b ∈ SY, (pF (a, z) * pG (b, z) / pZ z) * (-Real.log (pZ z)) =
          Real.negMulLog (pZ z) := by
        simp_rw [← Finset.sum_mul]
        have hsum_ab : ∑ a ∈ SX, ∑ b ∈ SY, pF (a, z) * pG (b, z) / pZ z = pZ z := by
          have : ∑ a ∈ SX, ∑ b ∈ SY, pF (a, z) * pG (b, z) / pZ z =
              (∑ a ∈ SX, pF (a, z)) * (∑ b ∈ SY, pG (b, z)) / pZ z := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [this, hsumF z, hsumG z, mul_div_cancel_right₀ _ (ne_of_gt hz)]
        rw [hsum_ab, Real.negMulLog]; ring
      rw [hA, hB, hC]
    · have hz0 : pZ z = 0 := le_antisymm (not_lt.mp hz) (mass_nonneg μ Z z)
      have hFa0 : ∀ a ∈ SX, pF (a, z) = 0 := fun a ha => by
        have hle : pF (a, z) ≤ pZ z := by
          rw [← hsumF z]; exact Finset.single_le_sum (f := fun a' => pF (a', z)) (fun a' _ => mass_nonneg _ _ _) ha
        exact le_antisymm (hz0 ▸ hle) (mass_nonneg _ _ _)
      have hGb0 : ∀ b ∈ SY, pG (b, z) = 0 := fun b hb => by
        have hle : pG (b, z) ≤ pZ z := by
          rw [← hsumG z]; exact Finset.single_le_sum (f := fun b' => pG (b', z)) (fun b' _ => mass_nonneg _ _ _) hb
        exact le_antisymm (hz0 ▸ hle) (mass_nonneg _ _ _)
      have s1 : ∑ a ∈ SX, Real.negMulLog (pF (a, z)) = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hFa0 a ha, Real.negMulLog_zero]
      have s2 : ∑ b ∈ SY, Real.negMulLog (pG (b, z)) = 0 :=
        Finset.sum_eq_zero fun b hb => by rw [hGb0 b hb, Real.negMulLog_zero]
      have sL : ∑ a ∈ SX, ∑ b ∈ SY, Real.negMulLog (if 0 < pZ z then pF (a, z) * pG (b, z) / pZ z else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp only [hz, ite_false, Real.negMulLog_zero]
      rw [sL, s1, s2, hz0, Real.negMulLog_zero]; ring
  have hHF : H μ (fun ω => (F ω, Z ω)) = ∑ z ∈ SZ, ∑ a ∈ SX, Real.negMulLog (pF (a, z)) := by
    rw [H_eq_sum_of_superset μ (fun ω => (F ω, Z ω)) (SX ×ˢ SZ) (fun ω _ =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)]
    exact Finset.sum_product_right _ _ _
  have hHG : H μ (fun ω => (G ω, Z ω)) = ∑ z ∈ SZ, ∑ b ∈ SY, Real.negMulLog (pG (b, z)) := by
    rw [H_eq_sum_of_superset μ (fun ω => (G ω, Z ω)) (SY ×ˢ SZ) (fun ω _ =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)]
    exact Finset.sum_product_right _ _ _
  have hHZ : H μ Z = ∑ z ∈ SZ, Real.negMulLog (pZ z) :=
    H_eq_sum_of_superset μ Z SZ (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [h4, h4_split, ← hHF, ← hHG, ← hHZ]
  ring

end FinProb
end C3bPalomar
