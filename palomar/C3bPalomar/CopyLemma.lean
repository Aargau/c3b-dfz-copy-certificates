module

public import C3bPalomar.Entropy
public import C3bPalomar.CertData

/-!
# Soundness of Copy-Lemma Proofs (`DFZ1` and `E_k` for all `k ≥ 3`)

Bridges the kernel-verified `CopyAtom` derivations in `CertData.lean` (`dfz1_copy_proof_valid`,
`matus_E3_copy_proof_valid`, `matus_Ek_inductive_step_all_k`, `quad_pos_of_nonneg`) to genuine
discrete Shannon entropy inequalities over arbitrary finite probability spaces `FinProb Ω`.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace C3bPalomar

/-! ## Subset Projection for Bitmask-Indexed Random Variables -/

/-- Active bit positions (up to bit 11, covering all recipes up to 8 variables). -/
def maskBits (m : Nat) : List Nat :=
  (List.range 12).filter (fun i => (m &&& (1 <<< i)) != 0)

/-- Projection of a `Nat`-indexed family of variables `V` onto bitmask `m`. -/
def proj {Ω α : Type*} (V : Nat → Ω → α) (m : Nat) (ω : Ω) : List α :=
  (maskBits m).map (fun i => V i ω)

/-- Extract the bit position of a single power-of-2 mask `< 256`. -/
def bitPos (s : Nat) : Nat :=
  if s == 1 then 0
  else if s == 2 then 1
  else if s == 4 then 2
  else if s == 8 then 3
  else if s == 16 then 4
  else if s == 32 then 5
  else if s == 64 then 6
  else if s == 128 then 7
  else 8

lemma bitPos_pow (s : Nat) (h : isPow2 s = true) (hlt : s < 256) :
    (1 <<< bitPos s) = s ∧ bitPos s < 8 := by
  have hgrid : ∀ a < 16, ∀ b < 16,
      isPow2 (16 * a + b) = true → (1 <<< bitPos (16 * a + b)) = 16 * a + b ∧ bitPos (16 * a + b) < 8 := by
    decide
  have h1 := hgrid (s / 16) (by omega) (s % 16) (by omega)
  have heq : 16 * (s / 16) + s % 16 = s := by omega
  rw [heq] at h1
  exact h1 h

lemma maskBits_zero : maskBits 0 = [] := by decide

lemma proj_zero_const {Ω α : Type*} (V : Nat → Ω → α) :
    proj V 0 = fun _ => ([] : List α) := by
  funext ω; simp [proj, maskBits_zero]

lemma H_proj_zero {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (V : Nat → Ω → α) :
    FinProb.H μ (proj V 0) = 0 := by
  rw [proj_zero_const]; exact FinProb.H_const μ []

lemma proj_eq_iff {Ω α : Type*} (V : Nat → Ω → α) (m : Nat) (ω₁ ω₂ : Ω) :
    proj V m ω₁ = proj V m ω₂ ↔ ∀ i ∈ maskBits m, V i ω₁ = V i ω₂ := by
  simp only [proj]
  induction maskBits m with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma mem_maskBits_iff (m i : Nat) :
    i ∈ maskBits m ↔ i < 12 ∧ (m &&& (1 <<< i)) != 0 := by
  simp [maskBits, List.mem_filter, List.mem_range]

lemma lor_eq_zero_iff (a b : Nat) : (a ||| b) = 0 → a = 0 ∧ b = 0 := by
  intro h
  constructor
  · apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => Nat.testBit n k) h
    simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk ⊢
    exact hk.1
  · apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => Nat.testBit n k) h
    simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hk ⊢
    exact hk.2

lemma listGet_none_of_ge {α : Type*} (l : List α) (k : Nat) (hk : l.length ≤ k) :
    listGet? l k = none := by
  induction l generalizing k with
  | nil => rfl
  | cons _ _ ih =>
    cases k with
    | zero => simp at hk
    | succ k' => exact ih k' (Nat.le_of_succ_le_succ hk)

lemma listGet_mem {α : Type*} (l : List α) (k : Nat) (x : α) (h : listGet? l k = some x) :
    x ∈ l := by
  induction l generalizing k with
  | nil => cases h
  | cons y ys ih =>
    cases k with
    | zero => simp [listGet?] at h; subst h; exact List.mem_cons_self
    | succ k' => exact List.mem_cons_of_mem _ (ih k' h)

lemma listGet_some_of_lt {α : Type*} (l : List α) (k : Nat) (hk : k < l.length) :
    ∃ x, listGet? l k = some x ∧ x ∈ l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    cases k with
    | zero => exact ⟨y, rfl, List.mem_cons_self⟩
    | succ k' =>
      rcases ih k' (Nat.lt_of_succ_lt_succ hk) with ⟨x, hg, hm⟩
      exact ⟨x, hg, List.mem_cons_of_mem _ hm⟩

lemma mem_maskBits_or (m₁ m₂ i : Nat) :
    i ∈ maskBits (m₁ ||| m₂) ↔ i ∈ maskBits m₁ ∨ i ∈ maskBits m₂ := by
  simp only [mem_maskBits_iff]
  constructor
  · rintro ⟨hi, h⟩
    have hbit : ((m₁ ||| m₂) &&& (1 <<< i)) = ((m₁ &&& (1 <<< i)) ||| (m₂ &&& (1 <<< i))) := by
      simp [Nat.and_or_distrib_right]
    rw [hbit] at h
    by_cases h1 : (m₁ &&& (1 <<< i)) != 0
    · exact Or.inl ⟨hi, h1⟩
    · right; refine ⟨hi, ?_⟩
      simp only [bne_iff_ne, ne_eq, not_not] at h1
      rw [h1, Nat.zero_or] at h
      exact h
  · rintro (⟨hi, h1⟩ | ⟨hi, h2⟩)
    · refine ⟨hi, ?_⟩
      have hbit : ((m₁ ||| m₂) &&& (1 <<< i)) = ((m₁ &&& (1 <<< i)) ||| (m₂ &&& (1 <<< i))) := by
        simp [Nat.and_or_distrib_right]
      rw [hbit]
      simp only [bne_iff_ne, ne_eq] at h1 ⊢
      intro hz
      exact h1 (lor_eq_zero_iff _ _ hz).1
    · refine ⟨hi, ?_⟩
      have hbit : ((m₁ ||| m₂) &&& (1 <<< i)) = ((m₁ &&& (1 <<< i)) ||| (m₂ &&& (1 <<< i))) := by
        simp [Nat.and_or_distrib_right]
      rw [hbit]
      simp only [bne_iff_ne, ne_eq] at h2 ⊢
      intro hz
      exact h2 (lor_eq_zero_iff _ _ hz).2

lemma mem_maskBits_of_subset (m₁ m₂ : Nat) (hsub : (m₁ &&& m₂) == m₁) (i : Nat)
    (hi : i ∈ maskBits m₁) : i ∈ maskBits m₂ := by
  rw [mem_maskBits_iff] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have heq : m₁ &&& m₂ = m₁ := eq_of_beq hsub
  have h1 := hi.2
  rw [← heq, Nat.and_assoc] at h1
  simp only [bne_iff_ne, ne_eq] at h1 ⊢
  intro hz
  rw [hz, Nat.and_zero] at h1
  exact h1 rfl

lemma H_proj_mono {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (V : Nat → Ω → α)
    (m₁ m₂ : Nat) (hsub : (m₁ &&& m₂) == m₁) :
    FinProb.H μ (proj V m₁) ≤ FinProb.H μ (proj V m₂) := by
  -- Express proj V m₁ as a deterministic function of proj V m₂ via FinProb.H_eq_of_supp_equiv + H_map_le
  have hpair : FinProb.H μ (proj V m₂) = FinProb.H μ (fun ω => (proj V m₁ ω, proj V m₂ ω)) := by
    refine FinProb.H_eq_of_supp_equiv μ _ _ ?_ ?_
    · intro ω₁ ω₂ _ _ h2
      refine Prod.ext ?_ h2
      rw [proj_eq_iff] at h2 ⊢
      intro i hi
      exact h2 i (mem_maskBits_of_subset m₁ m₂ hsub i hi)
    · intro ω₁ ω₂ _ _ hp
      exact (Prod.mk.inj hp).2
  rw [hpair]
  exact FinProb.H_map_le μ (fun ω => (proj V m₁ ω, proj V m₂ ω)) Prod.fst

lemma H_proj_submod {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (V : Nat → Ω → α)
    (x y z : Nat) :
    0 ≤ FinProb.H μ (proj V (x ||| z)) + FinProb.H μ (proj V (y ||| z)) -
        FinProb.H μ (proj V z) - FinProb.H μ (proj V (x ||| y ||| z)) := by
  have hxz : FinProb.H μ (proj V (x ||| z)) = FinProb.H μ (fun ω => (proj V x ω, proj V z ω)) := by
    refine FinProb.H_eq_of_supp_equiv μ _ _ ?_ ?_
    · intro ω₁ ω₂ _ _ h
      rw [proj_eq_iff] at h
      refine Prod.ext ((proj_eq_iff _ _ _ _).mpr ?_) ((proj_eq_iff _ _ _ _).mpr ?_)
      · intro i hi; exact h i ((mem_maskBits_or x z i).mpr (Or.inl hi))
      · intro i hi; exact h i ((mem_maskBits_or x z i).mpr (Or.inr hi))
    · intro ω₁ ω₂ _ _ h
      rcases Prod.mk.inj h with ⟨hx, hz⟩
      rw [proj_eq_iff] at hx hz ⊢
      intro i hi
      rcases (mem_maskBits_or x z i).mp hi with h1 | h2
      · exact hx i h1
      · exact hz i h2
  have hyz : FinProb.H μ (proj V (y ||| z)) = FinProb.H μ (fun ω => (proj V y ω, proj V z ω)) := by
    refine FinProb.H_eq_of_supp_equiv μ _ _ ?_ ?_
    · intro ω₁ ω₂ _ _ h
      rw [proj_eq_iff] at h
      refine Prod.ext ((proj_eq_iff _ _ _ _).mpr ?_) ((proj_eq_iff _ _ _ _).mpr ?_)
      · intro i hi; exact h i ((mem_maskBits_or y z i).mpr (Or.inl hi))
      · intro i hi; exact h i ((mem_maskBits_or y z i).mpr (Or.inr hi))
    · intro ω₁ ω₂ _ _ h
      rcases Prod.mk.inj h with ⟨hy, hz⟩
      rw [proj_eq_iff] at hy hz ⊢
      intro i hi
      rcases (mem_maskBits_or y z i).mp hi with h1 | h2
      · exact hy i h1
      · exact hz i h2
  have hxyz : FinProb.H μ (proj V (x ||| y ||| z)) =
      FinProb.H μ (fun ω => ((proj V x ω, proj V y ω), proj V z ω)) := by
    refine FinProb.H_eq_of_supp_equiv μ _ _ ?_ ?_
    · intro ω₁ ω₂ _ _ h
      rw [proj_eq_iff] at h
      refine Prod.ext (Prod.ext ((proj_eq_iff _ _ _ _).mpr ?_) ((proj_eq_iff _ _ _ _).mpr ?_))
        ((proj_eq_iff _ _ _ _).mpr ?_)
      · intro i hi; exact h i ((mem_maskBits_or _ _ i).mpr (Or.inl ((mem_maskBits_or _ _ i).mpr (Or.inl hi))))
      · intro i hi; exact h i ((mem_maskBits_or _ _ i).mpr (Or.inl ((mem_maskBits_or _ _ i).mpr (Or.inr hi))))
      · intro i hi; exact h i ((mem_maskBits_or _ _ i).mpr (Or.inr hi))
    · intro ω₁ ω₂ _ _ h
      rcases Prod.mk.inj h with ⟨hxy, hz⟩
      rcases Prod.mk.inj hxy with ⟨hx, hy⟩
      rw [proj_eq_iff] at hx hy hz ⊢
      intro i hi
      rcases (mem_maskBits_or _ _ i).mp hi with h1 | h3
      · rcases (mem_maskBits_or _ _ i).mp h1 with h1a | h1b
        · exact hx i h1a
        · exact hy i h1b
      · exact hz i h3
  rw [hxz, hyz, hxyz]
  have hs := FinProb.H_submod μ (proj V x) (proj V y) (proj V z)
  linarith

/-! ## Linear Evaluation of `addMaskInt` and `addMaskPoly` -/

def evalMaskList (h : Nat → ℝ) (kvs : List (Nat × Int)) : ℝ :=
  kvs.foldl (fun acc kv => acc + (kv.2 : ℝ) * h kv.1) 0

lemma foldl_eval_shift (h : Nat → ℝ) (kvs : List (Nat × Int)) (init : ℝ) :
    kvs.foldl (fun acc kv => acc + (kv.2 : ℝ) * h kv.1) init = init + evalMaskList h kvs := by
  induction kvs generalizing init with
  | nil => simp [evalMaskList]
  | cons kv rest ih =>
    simp only [evalMaskList, List.foldl_cons, zero_add] at ih ⊢
    rw [ih (init + (kv.2 : ℝ) * h kv.1), ih ((kv.2 : ℝ) * h kv.1)]
    ring

lemma evalMaskList_cons (h : Nat → ℝ) (kv : Nat × Int) (rest : List (Nat × Int)) :
    evalMaskList h (kv :: rest) = (kv.2 : ℝ) * h kv.1 + evalMaskList h rest := by
  simp only [evalMaskList, List.foldl_cons, zero_add]
  exact foldl_eval_shift h rest _

lemma evalMaskList_pair (h : Nat → ℝ) (a b : Nat) (va vb : Int) :
    evalMaskList h [(a, va), (b, vb)] = (va : ℝ) * h a + (vb : ℝ) * h b := by
  simp [evalMaskList]

lemma evalMaskList_cmi (h : Nat → ℝ) (x y z : Nat) :
    evalMaskList h (cmiTerms x y z) = h (x ||| z) + h (y ||| z) - h z - h (x ||| y ||| z) := by
  simp [cmiTerms, evalMaskList]; ring

lemma evalMaskList_addMaskInt (h : Nat → ℝ) (h0 : h 0 = 0) (m : Nat) (v : Int) (acc : List (Nat × Int)) :
    evalMaskList h (addMaskInt m v acc) = evalMaskList h acc + (v : ℝ) * h m := by
  unfold addMaskInt
  by_cases hm0 : m == 0
  · have hm : m = 0 := eq_of_beq hm0
    simp [hm, h0]
  · by_cases hv0 : v == 0
    · have hv : v = 0 := eq_of_beq hv0
      simp [hm0, hv]
    · simp only [hm0, hv0, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      induction acc with
      | nil => simp [addMaskInt.go, evalMaskList]
      | cons kv rest ih =>
        obtain ⟨k, cur⟩ := kv
        simp only [addMaskInt.go]
        by_cases hkm : k == m
        · have hk : k = m := eq_of_beq hkm
          subst hk
          simp only [hkm, ↓reduceIte]
          by_cases hnv : cur + v == 0
          · have hcv : cur + v = 0 := eq_of_beq hnv
            simp only [hnv, ↓reduceIte]
            rw [evalMaskList_cons]; dsimp only
            have hcast : ((cur : ℝ) + (v : ℝ)) = 0 := by exact_mod_cast hcv
            have hz : (cur : ℝ) * h k + (v : ℝ) * h k = 0 := by linear_combination hcast * h k
            linarith
          · simp only [hnv, Bool.false_eq_true, ↓reduceIte]
            rw [evalMaskList_cons, evalMaskList_cons]; dsimp only
            push_cast; ring
        · simp only [hkm, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : m < k
          · simp only [hlt, ↓reduceIte]
            rw [evalMaskList_cons, evalMaskList_cons]; dsimp only
            ring
          · simp only [hlt, ↓reduceIte]
            rw [evalMaskList_cons, evalMaskList_cons, ih]; dsimp only
            ring

lemma evalMaskList_foldl_add (h : Nat → ℝ) (h0 : h 0 = 0) (scale : Int)
    (kvs : List (Nat × Int)) (acc : List (Nat × Int)) :
    evalMaskList h (kvs.foldl (fun a p => addMaskInt p.1 (scale * p.2) a) acc) =
      evalMaskList h acc + (scale : ℝ) * evalMaskList h kvs := by
  induction kvs generalizing acc with
  | nil => simp [evalMaskList]
  | cons kv rest ih =>
    simp only [List.foldl_cons]
    rw [ih, evalMaskList_addMaskInt h h0, evalMaskList_cons]
    push_cast; ring

lemma evalMaskList_normalizeTarget (h : Nat → ℝ) (h0 : h 0 = 0) (scale : Int) (kvs : List (Nat × Int)) :
    evalMaskList h (normalizeTarget scale kvs) = (scale : ℝ) * evalMaskList h kvs := by
  unfold normalizeTarget
  rw [evalMaskList_foldl_add h h0 scale kvs []]
  simp [evalMaskList]

/-! ## Copy-Lemma Recipe Realization -/

/-- Helper: execute ONE conditional-copy step `(srcs, z)` on a valid `(μ, V)` with `old = (1 <<< n) - 1`. -/
noncomputable def execOneStep {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (V : Nat → Ω → α)
    (nBits : Nat) (srcs : List Nat) (z : Nat) :
    FinProb (Ω × Ω) × (Nat → (Ω × Ω) → α) :=
  let μ' := FinProb.condCopy μ (proj V z)
  let V' : Nat → (Ω × Ω) → α := fun i q =>
    if i < nBits then V i q.1
    else
      match listGet? srcs (i - nBits) with
      | some s => V (bitPos s) q.2
      | none => V 0 q.2
  (μ', V')

lemma execOneStep_old_sameLaw {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (V : Nat → Ω → α)
    (nBits : Nat) (srcs : List Nat) (z : Nat) (m : Nat)
    (hm : ∀ i ∈ maskBits m, i < nBits) :
    FinProb.SameLaw (execOneStep μ V nBits srcs z).1 (proj (execOneStep μ V nBits srcs z).2 m) μ (proj V m) := by
  have hfn : proj (execOneStep μ V nBits srcs z).2 m = (proj V m) ∘ Prod.fst := by
    funext q
    simp only [proj, Function.comp_apply, execOneStep]
    refine List.map_congr_left fun i hi => ?_
    simp [hm i hi]
  rw [hfn]
  exact FinProb.sameLaw_comp (FinProb.condCopy_fst_sameLaw μ (proj V z)) (proj V m)

lemma maskBits_lt_of_and (m nBits : Nat) (h : (m &&& ((1 <<< nBits) - 1)) = m) (hn : nBits ≤ 8) :
    ∀ i ∈ maskBits m, i < nBits := by
  intro i hi
  rw [mem_maskBits_iff] at hi
  by_contra hge
  have hle : nBits ≤ i := Nat.le_of_not_lt hge
  have hzero : (((1 <<< nBits) - 1) &&& (1 <<< i)) = 0 := by
    have : ∀ n ≤ 8, ∀ j < 12, n ≤ j → (((1 <<< n) - 1) &&& (1 <<< j)) = 0 := by decide
    exact this nBits hn i hi.1 hle
  have h2 := hi.2
  rw [← h, Nat.and_assoc, hzero, Nat.and_zero] at h2
  exact (bne_iff_ne.mp h2) rfl

lemma execOneStep_ci_zero {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (V : Nat → Ω → α)
    (nBits : Nat) (srcs : List Nat) (z : Nat)
    (hn : nBits + srcs.length ≤ 8)
    (hz : (z &&& ((1 <<< nBits) - 1)) = z) :
    let old := (1 <<< nBits) - 1
    let fresh := ((1 <<< srcs.length) - 1) <<< nBits
    let res := execOneStep μ V nBits srcs z
    FinProb.H res.1 (proj res.2 (fresh ||| z)) +
    FinProb.H res.1 (proj res.2 (old ||| z)) -
    FinProb.H res.1 (proj res.2 z) -
    FinProb.H res.1 (proj res.2 (fresh ||| old ||| z)) = 0 := by
  intro old fresh res
  have hn8 : nBits ≤ 8 := Nat.le_trans (Nat.le_add_right _ _) hn
  let F : Ω → List α := proj V old
  let G : Ω → List α := fun ω => (maskBits fresh).map (fun i =>
    match listGet? srcs (i - nBits) with | some s => V (bitPos s) ω | none => V 0 ω)
  let Z : Ω → List α := proj V z
  have hG_eq : proj res.2 fresh = fun q => G q.2 := by
    funext q
    simp only [proj, G, res, execOneStep]
    refine List.map_congr_left fun i hi => ?_
    have hge : ¬ (i < nBits) := by
      have : ∀ n ≤ 8, ∀ k ≤ 8, n + k ≤ 8 → ∀ j ∈ maskBits (((1 <<< k) - 1) <<< n), ¬ (j < n) := by decide
      exact this nBits hn8 srcs.length (Nat.le_trans (Nat.le_add_left _ _) hn) hn i hi
    simp [hge]
  have hF_eq : proj res.2 old = fun q => F q.1 := by
    funext q
    simp only [proj, F, res, execOneStep]
    refine List.map_congr_left fun i hi => ?_
    have hlt : i < nBits := maskBits_lt_of_and old nBits (Nat.and_self _) hn8 i hi
    simp [hlt]
  have hZ_eq : proj res.2 z = fun q => Z q.1 := by
    funext q
    simp only [proj, Z, res, execOneStep]
    refine List.map_congr_left fun i hi => ?_
    have hlt : i < nBits := maskBits_lt_of_and z nBits hz hn8 i hi
    simp [hlt]
  have h1 : FinProb.H res.1 (proj res.2 (fresh ||| z)) = FinProb.H res.1 (fun q => (G q.2, Z q.1)) := by
    refine FinProb.H_eq_of_supp_equiv _ _ _ ?_ ?_
    · intro q₁ q₂ _ _ h
      rw [proj_eq_iff] at h
      refine Prod.ext ?_ ?_
      · have : proj res.2 fresh q₁ = proj res.2 fresh q₂ := (proj_eq_iff _ _ _ _).mpr fun i hi => h i ((mem_maskBits_or _ _ i).mpr (Or.inl hi))
        simpa [hG_eq] using this
      · have : proj res.2 z q₁ = proj res.2 z q₂ := (proj_eq_iff _ _ _ _).mpr fun i hi => h i ((mem_maskBits_or _ _ i).mpr (Or.inr hi))
        simpa [hZ_eq] using this
    · intro q₁ q₂ _ _ h
      rcases Prod.mk.inj h with ⟨hg, hzq⟩
      have hg' : proj res.2 fresh q₁ = proj res.2 fresh q₂ := by simpa [hG_eq] using hg
      have hz' : proj res.2 z q₁ = proj res.2 z q₂ := by simpa [hZ_eq] using hzq
      rw [proj_eq_iff] at hg' hz' ⊢
      intro i hi
      rcases (mem_maskBits_or _ _ i).mp hi with h1 | h2
      · exact hg' i h1
      · exact hz' i h2
  have h2 : FinProb.H res.1 (proj res.2 (old ||| z)) = FinProb.H res.1 (fun q => (F q.1, Z q.1)) := by
    refine FinProb.H_eq_of_supp_equiv _ _ _ ?_ ?_
    · intro q₁ q₂ _ _ h
      rw [proj_eq_iff] at h
      refine Prod.ext ?_ ?_
      · have : proj res.2 old q₁ = proj res.2 old q₂ := (proj_eq_iff _ _ _ _).mpr fun i hi => h i ((mem_maskBits_or _ _ i).mpr (Or.inl hi))
        simpa [hF_eq] using this
      · have : proj res.2 z q₁ = proj res.2 z q₂ := (proj_eq_iff _ _ _ _).mpr fun i hi => h i ((mem_maskBits_or _ _ i).mpr (Or.inr hi))
        simpa [hZ_eq] using this
    · intro q₁ q₂ _ _ h
      rcases Prod.mk.inj h with ⟨hf, hzq⟩
      have hf' : proj res.2 old q₁ = proj res.2 old q₂ := by simpa [hF_eq] using hf
      have hz' : proj res.2 z q₁ = proj res.2 z q₂ := by simpa [hZ_eq] using hzq
      rw [proj_eq_iff] at hf' hz' ⊢
      intro i hi
      rcases (mem_maskBits_or _ _ i).mp hi with h1 | h2
      · exact hf' i h1
      · exact hz' i h2
  have h3 : FinProb.H res.1 (proj res.2 z) = FinProb.H res.1 (fun q => Z q.1) := by rw [hZ_eq]
  have h4 : FinProb.H res.1 (proj res.2 (fresh ||| old ||| z)) = FinProb.H res.1 (fun q => ((F q.1, G q.2), Z q.1)) := by
    refine FinProb.H_eq_of_supp_equiv _ _ _ ?_ ?_
    · intro q₁ q₂ _ _ h
      rw [proj_eq_iff] at h
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · have : proj res.2 old q₁ = proj res.2 old q₂ := (proj_eq_iff _ _ _ _).mpr fun i hi =>
          h i ((mem_maskBits_or _ _ i).mpr (Or.inl ((mem_maskBits_or _ _ i).mpr (Or.inr hi))))
        simpa [hF_eq] using this
      · have : proj res.2 fresh q₁ = proj res.2 fresh q₂ := (proj_eq_iff _ _ _ _).mpr fun i hi =>
          h i ((mem_maskBits_or _ _ i).mpr (Or.inl ((mem_maskBits_or _ _ i).mpr (Or.inl hi))))
        simpa [hG_eq] using this
      · have : proj res.2 z q₁ = proj res.2 z q₂ := (proj_eq_iff _ _ _ _).mpr fun i hi =>
          h i ((mem_maskBits_or _ _ i).mpr (Or.inr hi))
        simpa [hZ_eq] using this
    · intro q₁ q₂ _ _ h
      rcases Prod.mk.inj h with ⟨hfg, hzq⟩
      rcases Prod.mk.inj hfg with ⟨hf, hg⟩
      have hf' : proj res.2 old q₁ = proj res.2 old q₂ := by simpa [hF_eq] using hf
      have hg' : proj res.2 fresh q₁ = proj res.2 fresh q₂ := by simpa [hG_eq] using hg
      have hz' : proj res.2 z q₁ = proj res.2 z q₂ := by simpa [hZ_eq] using hzq
      rw [proj_eq_iff] at hf' hg' hz' ⊢
      intro i hi
      rcases (mem_maskBits_or _ _ i).mp hi with h1 | h3
      · rcases (mem_maskBits_or _ _ i).mp h1 with h1a | h1b
        · exact hg' i h1a
        · exact hf' i h1b
      · exact hz' i h3
  rw [h1, h2, h3, h4]
  dsimp only [res, execOneStep]
  have hcmi := FinProb.condCopy_cmi_zero μ Z F G
  linarith

/-- Helper: copy-isomorphism `H(t ||| p) = H(orig(t) ||| p)` after one copy step `(srcs, z)`. -/
lemma execOneStep_copyEq_zero {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (V : Nat → Ω → α)
    (nBits : Nat) (srcs : List Nat) (z t p : Nat)
    (hn : nBits + srcs.length ≤ 8)
    (hz : (z &&& ((1 <<< nBits) - 1)) = z)
    (ht_pos : t > 0)
    (ht_sub : (t &&& (((1 <<< srcs.length) - 1) <<< nBits)) = t)
    (hp_sub : (p &&& z) = p)
    (hsrcs_ok : ∀ s ∈ srcs, isPow2 s = true ∧ (s &&& ((1 <<< nBits) - 1)) = s) :
    let fresh := ((1 <<< srcs.length) - 1) <<< nBits
    let orig := origOf fresh t srcs
    let res := execOneStep μ V nBits srcs z
    FinProb.H res.1 (proj res.2 (t ||| p)) - FinProb.H res.1 (proj res.2 (orig ||| p)) = 0 := by
  intro fresh orig res
  -- Notice: on supp(res.1), Z q.1 = Z q.2 (hence proj V p q.1 = proj V p q.2!),
  -- AND for every bit i in t, V' i q = V (bitPos srcs[i - nBits]) q.2,
  -- whose set of bitPos values is EXACTLY maskBits orig!
  -- Therefore proj res.2 (t ||| p) is support-equivalent to (fun q => proj V (orig ||| p) q.2),
  -- which has SameLaw as (fun q => proj V (orig ||| p) q.1) = proj res.2 (orig ||| p)!!
  have hn8 : nBits ≤ 8 := Nat.le_trans (Nat.le_add_right _ _) hn
  have hlen : bitLen fresh - srcs.length = nBits := by
    have : ∀ n ≤ 8, ∀ k ≤ 8, k > 0 → n + k ≤ 8 → bitLen (((1 <<< k) - 1) <<< n) - k = n := by decide
    have hk : srcs.length > 0 := by
      by_contra h0
      have hlen0 : srcs.length = 0 := Nat.eq_zero_of_not_pos h0
      simp [hlen0] at ht_sub
      omega
    exact this nBits hn8 srcs.length (Nat.le_trans (Nat.le_add_left _ _) hn) hk hn
  have hp_old : (p &&& ((1 <<< nBits) - 1)) = p := by
    rw [← hp_sub, Nat.and_assoc, hz]
  -- Prove orig bits match {bitPos srcs[i - nBits] | i ∈ maskBits t}!
  have horig_bits : ∀ j < 12,
      (j ∈ maskBits orig) ↔ ∃ i ∈ maskBits t, listGet? srcs (i - nBits) = some (1 <<< j) := by
    -- Helper on origOf.go
    have hgo : ∀ (pos : Nat) (rem : List Nat) (acc : Nat),
        (∀ s ∈ rem, isPow2 s = true ∧ s < 256) →
        ∀ j < 12,
          (j ∈ maskBits (origOf.go t pos rem acc)) ↔
          (j ∈ maskBits acc ∨ ∃ idx < rem.length, (pos + idx) ∈ maskBits t ∧ listGet? rem idx = some (1 <<< j)) := by
      intro pos rem
      induction rem generalizing pos with
      | nil =>
        intro acc _ j _
        simp [origOf.go]
      | cons s ss ih =>
        intro acc hrem j hj
        simp only [origOf.go]
        have hs := hrem s List.mem_cons_self
        have hss : ∀ s' ∈ ss, isPow2 s' = true ∧ s' < 256 := fun s' hs' => hrem s' (List.mem_cons_of_mem _ hs')
        rw [ih (pos + 1) _ hss j hj]
        constructor
        · intro h
          rcases h with hacc | ⟨idx, hidx, hbit, hget⟩
          · split_ifs at hacc with htpos
            · rcases (mem_maskBits_or _ _ j).mp hacc with ha | hsj
              · exact Or.inl ha
              · right; refine ⟨0, Nat.zero_lt_succ _, ?_, ?_⟩
                · rw [Nat.add_zero, mem_maskBits_iff]
                  have hpos12 : pos < 12 := by
                    by_contra hge
                    have ht_lt : t < 256 := by
                      have : ∀ n ≤ 8, ∀ k ≤ 8, n + k ≤ 8 → (((1 <<< k) - 1) <<< n) < 256 := by decide
                      have hf_lt := this nBits hn8 srcs.length (Nat.le_trans (Nat.le_add_left _ _) hn) hn
                      have hle : (t &&& fresh) ≤ fresh := Nat.and_le_right
                      rw [ht_sub] at hle
                      exact Nat.lt_of_le_of_lt hle hf_lt
                    have hzero : (t &&& (1 <<< pos)) = 0 := by
                      apply Nat.eq_of_testBit_eq; intro k
                      simp only [Nat.testBit_and, Nat.zero_testBit]
                      by_cases hkp : k = pos
                      · subst hkp
                        have hlt2 : t < 2 ^ k := Nat.lt_of_lt_of_le ht_lt
                          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans (by decide : 8 ≤ 12) (Nat.le_of_not_lt hge)))
                        rw [Nat.testBit_lt_two_pow hlt2, Bool.false_and]
                      · have hbit : Nat.testBit (1 <<< pos) k = false := by
                          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
                          simp [Ne.symm hkp]
                        rw [hbit, Bool.and_false]
                    simp [hzero] at htpos
                  exact ⟨hpos12, htpos⟩
                · simp only [listGet?]
                  have hbp := bitPos_pow s hs.1 hs.2
                  rw [← hbp.1] at hsj ⊢
                  have hjeq : j = bitPos s := by
                    have : ∀ a < 12, ∀ b < 8, a ∈ maskBits (1 <<< b) → a = b := by decide
                    exact this j hj (bitPos s) hbp.2 hsj
                  rw [hjeq]
            · exact Or.inl hacc
          · right; refine ⟨idx + 1, Nat.succ_lt_succ hidx, ?_, hget⟩
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbit
        · intro h
          rcases h with ha | ⟨idx, hidx, hbit, hget⟩
          · left
            split_ifs
            · exact (mem_maskBits_or _ _ j).mpr (Or.inl ha)
            · exact ha
          · cases idx with
            | zero =>
              simp only [Nat.add_zero, listGet?, Option.some.injEq] at hbit hget
              subst hget
              left
              have htpos : (t &&& (1 <<< pos)) != 0 := (mem_maskBits_iff t pos).mp hbit |>.2
              simp only [htpos, ↓reduceIte]
              refine (mem_maskBits_or _ _ j).mpr (Or.inr ?_)
              rw [mem_maskBits_iff]
              refine ⟨hj, ?_⟩
              have : ∀ a < 12, ((1 <<< a) &&& (1 <<< a)) != 0 := by decide
              exact this j hj
            | succ idx' =>
              right
              refine ⟨idx', Nat.lt_of_succ_lt_succ hidx, ?_, hget⟩
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbit
    intro j hj
    have hsrcs256 : ∀ s ∈ srcs, isPow2 s = true ∧ s < 256 := fun s hs => by
      have h1 := hsrcs_ok s hs
      refine ⟨h1.1, ?_⟩
      have hle : (s &&& ((1 <<< nBits) - 1)) ≤ (1 <<< nBits) - 1 := Nat.and_le_right
      rw [h1.2] at hle
      have : ∀ n ≤ 8, (1 <<< n) - 1 < 256 := by decide
      exact Nat.lt_of_le_of_lt hle (this nBits hn8)
    have horig_def : orig = origOf.go t nBits srcs 0 := by
      simp only [orig, origOf, hlen]
    rw [horig_def, hgo nBits srcs 0 hsrcs256 j hj]
    simp only [maskBits_zero, List.not_mem_nil, false_or]
    constructor
    · rintro ⟨idx, _, hbit, hget⟩
      exact ⟨nBits + idx, hbit, by simpa [Nat.add_sub_cancel_left] using hget⟩
    · rintro ⟨i, hi, hget⟩
      have hge : nBits ≤ i := by
        by_contra hlt
        have : ∀ n ≤ 8, ∀ k ≤ 8, n + k ≤ 8 → ∀ j ∈ maskBits (((1 <<< k) - 1) <<< n), n ≤ j := by decide
        have hmem_f : i ∈ maskBits fresh := mem_maskBits_of_subset t fresh (beq_iff_eq.mpr ht_sub) i hi
        exact hlt (this nBits hn8 srcs.length (Nat.le_trans (Nat.le_add_left _ _) hn) hn i hmem_f)
      have hidx_lt : i - nBits < srcs.length := by
        by_contra hge2
        have hnone : listGet? srcs (i - nBits) = none := listGet_none_of_ge srcs (i - nBits) (Nat.le_of_not_lt hge2)
        rw [hnone] at hget; cases hget
      refine ⟨i - nBits, hidx_lt, ?_, hget⟩
      simpa [Nat.add_sub_of_le hge] using hi
  -- Now prove support-equivalence: proj res.2 (t ||| p) ↔ (fun q => proj V (orig ||| p) q.2)!
  have heq_snd : FinProb.H res.1 (proj res.2 (t ||| p)) = FinProb.H res.1 (fun q => proj V (orig ||| p) q.2) := by
    refine FinProb.H_eq_of_supp_equiv res.1 _ _ ?_ ?_
    · intro q₁ q₂ hq₁ hq₂ h
      have hz1 : proj V z q₁.1 = proj V z q₁.2 := ((FinProb.condCopy_pos_iff μ (proj V z) q₁.1 q₁.2).mp hq₁).1
      have hz2 : proj V z q₂.1 = proj V z q₂.2 := ((FinProb.condCopy_pos_iff μ (proj V z) q₂.1 q₂.2).mp hq₂).1
      rw [proj_eq_iff] at h hz1 hz2 ⊢
      intro j hj
      rcases (mem_maskBits_or orig p j).mp hj with ho | hp
      · have hj12 : j < 12 := (mem_maskBits_iff orig j).mp ho |>.1
        rcases (horig_bits j hj12).mp ho with ⟨i, hi_t, hget⟩
        have hti := h i ((mem_maskBits_or t p i).mpr (Or.inl hi_t))
        have hge : ¬ (i < nBits) := by
          have : ∀ n ≤ 8, ∀ k ≤ 8, n + k ≤ 8 → ∀ j ∈ maskBits (((1 <<< k) - 1) <<< n), ¬ (j < n) := by decide
          exact this nBits hn8 srcs.length (Nat.le_trans (Nat.le_add_left _ _) hn) hn i
            (mem_maskBits_of_subset t fresh (beq_iff_eq.mpr ht_sub) i hi_t)
        have hbp : bitPos (1 <<< j) = j := by
          have hj8 : j < 8 := by
            -- orig bits come from srcs which are < 2^nBits <= 256
            have hmem_s : (1 <<< j) ∈ srcs := listGet_mem srcs (i - nBits) (1 <<< j) hget
            have hs_ok := hsrcs_ok (1 <<< j) hmem_s
            have hle : ((1 <<< j) &&& ((1 <<< nBits) - 1)) ≤ (1 <<< nBits) - 1 := Nat.and_le_right
            rw [hs_ok.2] at hle
            have : ∀ n ≤ 8, ∀ a < 12, (1 <<< a) ≤ (1 <<< n) - 1 → a < 8 := by decide
            exact this nBits hn8 j hj12 hle
          have : ∀ a < 8, bitPos (1 <<< a) = a := by decide
          exact this j hj8
        simp only [res, execOneStep, hge, ↓reduceIte, hget, hbp] at hti
        exact hti
      · have hpi := h j ((mem_maskBits_or t p j).mpr (Or.inr hp))
        have hjlt : j < nBits := maskBits_lt_of_and p nBits hp_old hn8 j hp
        simp only [res, execOneStep, hjlt, ↓reduceIte] at hpi
        have hjz : j ∈ maskBits z := mem_maskBits_of_subset p z (beq_iff_eq.mpr hp_sub) j hp
        rw [← hz1 j hjz, ← hz2 j hjz]
        exact hpi
    · intro q₁ q₂ hq₁ hq₂ h
      have hz1 : proj V z q₁.1 = proj V z q₁.2 := ((FinProb.condCopy_pos_iff μ (proj V z) q₁.1 q₁.2).mp hq₁).1
      have hz2 : proj V z q₂.1 = proj V z q₂.2 := ((FinProb.condCopy_pos_iff μ (proj V z) q₂.1 q₂.2).mp hq₂).1
      rw [proj_eq_iff] at h hz1 hz2 ⊢
      intro i hi
      rcases (mem_maskBits_or t p i).mp hi with ht | hp
      · have hge : ¬ (i < nBits) := by
          have : ∀ n ≤ 8, ∀ k ≤ 8, n + k ≤ 8 → ∀ j ∈ maskBits (((1 <<< k) - 1) <<< n), ¬ (j < n) := by decide
          exact this nBits hn8 srcs.length (Nat.le_trans (Nat.le_add_left _ _) hn) hn i
            (mem_maskBits_of_subset t fresh (beq_iff_eq.mpr ht_sub) i ht)
        have hidx_lt : i - nBits < srcs.length := by
          have : ∀ n ≤ 8, ∀ k ≤ 8, n + k ≤ 8 → ∀ j ∈ maskBits (((1 <<< k) - 1) <<< n), j - n < k := by decide
          exact this nBits hn8 srcs.length (Nat.le_trans (Nat.le_add_left _ _) hn) hn i
            (mem_maskBits_of_subset t fresh (beq_iff_eq.mpr ht_sub) i ht)
        -- listGet? srcs (i - nBits) = some s
        have hget_ex : ∃ s, listGet? srcs (i - nBits) = some s ∧ s ∈ srcs :=
          listGet_some_of_lt srcs (i - nBits) hidx_lt
        rcases hget_ex with ⟨s, hget, hs_mem⟩
        have hs_ok := hsrcs_ok s hs_mem
        have hs256 : s < 256 := by
          have hle : (s &&& ((1 <<< nBits) - 1)) ≤ (1 <<< nBits) - 1 := Nat.and_le_right
          rw [hs_ok.2] at hle
          have : ∀ n ≤ 8, (1 <<< n) - 1 < 256 := by decide
          exact Nat.lt_of_le_of_lt hle (this nBits hn8)
        have hbp := bitPos_pow s hs_ok.1 hs256
        have hget2 : listGet? srcs (i - nBits) = some (1 <<< bitPos s) := by rw [hbp.1]; exact hget
        have hmem_orig : bitPos s ∈ maskBits orig := (horig_bits (bitPos s) (Nat.lt_trans hbp.2 (by decide))).mpr ⟨i, ht, hget2⟩
        simp only [res, execOneStep, hge, ↓reduceIte, hget]
        exact h (bitPos s) ((mem_maskBits_or orig p _).mpr (Or.inl hmem_orig))
      · have hilt : i < nBits := maskBits_lt_of_and p nBits hp_old hn8 i hp
        simp only [res, execOneStep, hilt, ↓reduceIte]
        have hiz : i ∈ maskBits z := mem_maskBits_of_subset p z (beq_iff_eq.mpr hp_sub) i hp
        rw [hz1 i hiz, hz2 i hiz]
        exact h i ((mem_maskBits_or orig p i).mpr (Or.inr hp))
  -- Also proj res.2 (orig ||| p) = fun q => proj V (orig ||| p) q.1
  have horig_old : ∀ j ∈ maskBits (orig ||| p), j < nBits := by
    intro j hj
    rcases (mem_maskBits_or orig p j).mp hj with ho | hp
    · have hj12 : j < 12 := (mem_maskBits_iff orig j).mp ho |>.1
      rcases (horig_bits j hj12).mp ho with ⟨i, _, hget⟩
      have hmem_s : (1 <<< j) ∈ srcs := listGet_mem srcs (i - nBits) (1 <<< j) hget
      have hs_ok := hsrcs_ok (1 <<< j) hmem_s
      have hle : ((1 <<< j) &&& ((1 <<< nBits) - 1)) ≤ (1 <<< nBits) - 1 := Nat.and_le_right
      rw [hs_ok.2] at hle
      have : ∀ n ≤ 8, ∀ a < 12, (1 <<< a) ≤ (1 <<< n) - 1 → a < n := by decide
      exact this nBits hn8 j hj12 hle
    · exact maskBits_lt_of_and p nBits hp_old hn8 j hp
  have hlaw1 : FinProb.H res.1 (proj res.2 (orig ||| p)) = FinProb.H μ (proj V (orig ||| p)) :=
    FinProb.H_eq_of_sameLaw (execOneStep_old_sameLaw μ V nBits srcs z (orig ||| p) horig_old)
  have hlaw2 : FinProb.H res.1 (fun q => proj V (orig ||| p) q.2) = FinProb.H μ (proj V (orig ||| p)) :=
    FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp (FinProb.condCopy_snd_sameLaw μ (proj V z)) (proj V (orig ||| p)))
  rw [heq_snd, hlaw1, hlaw2, sub_self]

/-! ## Soundness of `dfzRecipe`, `e3Recipe`, and `ekStepRecipe` -/

/-- Execute a multi-step recipe starting from 4 variables `(X₀, X₁, X₂, X₃)` (bits `0..3`, `nBits = 4`),
    returning an extended probability space preserving all `CI` and `copyEq` equalities at every step! -/
lemma exists_recipe_space {Ω : Type u} {α : Type v} [Fintype Ω] (μ : FinProb Ω) (V₀ : Nat → Ω → α)
    (recipe : List (List Nat × Nat)) :
    ∀ (steps : List (Nat × Nat × Nat × List Nat)) (allMask : Nat),
      stepInfo recipe = (steps, allMask) →
      recipe = dfzRecipe ∨ recipe = e3Recipe ∨ recipe = ekStepRecipe →
      ∃ (Ω' : Type u) (inst : Fintype Ω') (μ' : @FinProb Ω' inst) (V' : Nat → Ω' → α),
        (∀ m < 16, @FinProb.H Ω' (List α) inst μ' (proj V' m) = FinProb.H μ (proj V₀ m)) ∧
        (∀ a isIneq kvs, evalCopyAtom steps allMask a = some (isIneq, kvs) →
          if isIneq then 0 ≤ evalMaskList (@FinProb.H Ω' (List α) inst μ' ∘ proj V') kvs
          else evalMaskList (@FinProb.H Ω' (List α) inst μ' ∘ proj V') kvs = 0) := by
  intro steps allMask hinfo hrec
  have hcheck_atoms : ∀ {Ω' : Type u} [Fintype Ω'] (μ' : FinProb Ω') (V' : Nat → Ω' → α),
      (∀ s fresh old z srcs, listGet? steps s = some (fresh, old, z, srcs) →
        evalMaskList (FinProb.H μ' ∘ proj V') (cmiTerms fresh old z) = 0 ∧
        (∀ t p, t > 0 → (t &&& fresh) = t → (p &&& z) = p →
          evalMaskList (FinProb.H μ' ∘ proj V') [(t ||| p, 1), (origOf fresh t srcs ||| p, -1)] = 0)) →
      ∀ a isIneq kvs, evalCopyAtom steps allMask a = some (isIneq, kvs) →
        if isIneq then 0 ≤ evalMaskList (FinProb.H μ' ∘ proj V') kvs
        else evalMaskList (FinProb.H μ' ∘ proj V') kvs = 0 := by
    intro Ω' _ μ' V' hsteps a isIneq kvs heval
    cases a with
    | ci s =>
      simp only [evalCopyAtom] at heval
      cases hget : listGet? steps s with
      | none => rw [hget] at heval; cases heval
      | some st =>
        obtain ⟨fresh, old, z, srcs⟩ := st
        rw [hget] at heval; dsimp only at heval
        simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        exact (hsteps s fresh old z srcs hget).1
    | copyEq s t p =>
      simp only [evalCopyAtom] at heval
      cases hget : listGet? steps s with
      | none => rw [hget] at heval; cases heval
      | some st =>
        obtain ⟨fresh, old, z, srcs⟩ := st
        rw [hget] at heval; dsimp only at heval
        split_ifs at heval with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        exact (hsteps s fresh old z srcs hget).2 t p hc.1.1 hc.1.2 hc.2
    | mono x =>
      simp only [evalCopyAtom] at heval
      split_ifs at heval with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      simp only [↓reduceIte, evalMaskList_pair, Function.comp_apply]
      have hsub : ((allMask ^^^ x) &&& allMask) == (allMask ^^^ x) := by
        rw [beq_iff_eq]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hx : x &&& allMask = x := hc.2
        apply Nat.eq_of_testBit_eq; intro k
        have hkx := congrArg (fun n => Nat.testBit n k) hx
        simp only [Nat.testBit_and, Nat.testBit_xor] at hkx ⊢
        revert hkx
        cases Nat.testBit x k <;> cases Nat.testBit allMask k <;> decide
      have hle := H_proj_mono μ' V' (allMask ^^^ x) allMask hsub
      push_cast; linarith
    | submod x y z =>
      simp only [evalCopyAtom] at heval
      split_ifs at heval with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      simp only [↓reduceIte, evalMaskList_cmi, Function.comp_apply]
      exact H_proj_submod μ' V' x y z
  have hlift_cmi : ∀ {Ω₁ : Type u} [Fintype Ω₁] (μ₁ : FinProb Ω₁) (V₁ : Nat → Ω₁ → α)
      (nB : Nat) (srcs : List Nat) (z : Nat) (x y w : Nat),
      nB ≤ 8 → (x &&& ((1 <<< nB) - 1)) = x → (y &&& ((1 <<< nB) - 1)) = y → (w &&& ((1 <<< nB) - 1)) = w →
      evalMaskList (FinProb.H (execOneStep μ₁ V₁ nB srcs z).1 ∘ proj (execOneStep μ₁ V₁ nB srcs z).2) (cmiTerms x y w) =
      evalMaskList (FinProb.H μ₁ ∘ proj V₁) (cmiTerms x y w) := by
    intro Ω₁ _ μ₁ V₁ nB srcs z x y w hn hx hy hw
    have hmask : ∀ m, (m &&& ((1 <<< nB) - 1)) = m →
        FinProb.H (execOneStep μ₁ V₁ nB srcs z).1 (proj (execOneStep μ₁ V₁ nB srcs z).2 m) = FinProb.H μ₁ (proj V₁ m) :=
      fun m hm => FinProb.H_eq_of_sameLaw (execOneStep_old_sameLaw μ₁ V₁ nB srcs z m (maskBits_lt_of_and m nB hm hn))
    have hxw : ((x ||| w) &&& ((1 <<< nB) - 1)) = (x ||| w) := by rw [Nat.and_or_distrib_right, hx, hw]
    have hyw : ((y ||| w) &&& ((1 <<< nB) - 1)) = (y ||| w) := by rw [Nat.and_or_distrib_right, hy, hw]
    have hxyw : ((x ||| y ||| w) &&& ((1 <<< nB) - 1)) = (x ||| y ||| w) := by
      rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right, hx, hy, hw]
    simp only [evalMaskList_cmi, Function.comp_apply]
    rw [hmask _ hxw, hmask _ hyw, hmask _ hw, hmask _ hxyw]
  have hlift_eq : ∀ {Ω₁ : Type u} [Fintype Ω₁] (μ₁ : FinProb Ω₁) (V₁ : Nat → Ω₁ → α)
      (nB : Nat) (srcs : List Nat) (z : Nat) (a b : Nat),
      nB ≤ 8 → (a &&& ((1 <<< nB) - 1)) = a → (b &&& ((1 <<< nB) - 1)) = b →
      evalMaskList (FinProb.H (execOneStep μ₁ V₁ nB srcs z).1 ∘ proj (execOneStep μ₁ V₁ nB srcs z).2) [(a, 1), (b, -1)] =
      evalMaskList (FinProb.H μ₁ ∘ proj V₁) [(a, 1), (b, -1)] := by
    intro Ω₁ _ μ₁ V₁ nB srcs z a b hn ha hb
    have hmask : ∀ m, (m &&& ((1 <<< nB) - 1)) = m →
        FinProb.H (execOneStep μ₁ V₁ nB srcs z).1 (proj (execOneStep μ₁ V₁ nB srcs z).2 m) = FinProb.H μ₁ (proj V₁ m) :=
      fun m hm => FinProb.H_eq_of_sameLaw (execOneStep_old_sameLaw μ₁ V₁ nB srcs z m (maskBits_lt_of_and m nB hm hn))
    simp only [evalMaskList_pair, Function.comp_apply]
    rw [hmask _ ha, hmask _ hb]
  -- Case split on the 3 concrete recipes!
  rcases hrec with rfl | rfl | rfl
  · -- Case 1: dfzRecipe = [([1, 8], 6), ([2], 21)]
    have hst : steps = [(48, 15, 6, [1, 8]), (64, 63, 21, [2])] ∧ allMask = 127 := by
      have hcomp : stepInfo dfzRecipe = ([(48, 15, 6, [1, 8]), (64, 63, 21, [2])], 127) := by decide
      rw [hcomp] at hinfo; cases hinfo; exact ⟨rfl, rfl⟩
    rcases hst with ⟨rfl, rfl⟩
    let s1 := execOneStep μ V₀ 4 [1, 8] 6
    let s2 := execOneStep s1.1 s1.2 6 [2] 21
    refine ⟨(Ω × Ω) × (Ω × Ω), inferInstance, s2.1, s2.2, ?_, hcheck_atoms s2.1 s2.2 ?_⟩
    · intro m hm
      have hm4 : (m &&& 15) = m := (by decide : ∀ k < 16, (k &&& 15) = k) m hm
      have hm6 : (m &&& 63) = m := (by decide : ∀ k < 16, (k &&& 63) = k) m hm
      have h2 := FinProb.H_eq_of_sameLaw (execOneStep_old_sameLaw s1.1 s1.2 6 [2] 21 m (maskBits_lt_of_and m 6 hm6 (by decide)))
      have h1 := FinProb.H_eq_of_sameLaw (execOneStep_old_sameLaw μ V₀ 4 [1, 8] 6 m (maskBits_lt_of_and m 4 hm4 (by decide)))
      exact h2.trans h1
    · intro s fresh old z srcs hget
      cases s with
      | zero =>
        simp only [listGet?, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl, rfl, rfl⟩
        constructor
        · rw [hlift_cmi s1.1 s1.2 6 [2] 21 48 15 6 (by decide) (by decide) (by decide) (by decide)]
          simp only [evalMaskList_cmi, Function.comp_apply]
          exact execOneStep_ci_zero μ V₀ 4 [1, 8] 6 (by decide) (by decide)
        · intro t p ht htf hpz
          have htp6 : ((t ||| p) &&& 63) = (t ||| p) := by
            rw [Nat.and_or_distrib_right]
            have ht6 : (t &&& 63) = t := by
              calc (t &&& 63) = ((t &&& 48) &&& 63) := by rw [htf]
              _ = (t &&& (48 &&& 63)) := Nat.and_assoc _ _ _
              _ = (t &&& 48) := by rw [show 48 &&& 63 = 48 by decide]
              _ = t := htf
            have hp6 : (p &&& 63) = p := by
              calc (p &&& 63) = ((p &&& 6) &&& 63) := by rw [hpz]
              _ = (p &&& (6 &&& 63)) := Nat.and_assoc _ _ _
              _ = (p &&& 6) := by rw [show 6 &&& 63 = 6 by decide]
              _ = p := hpz
            rw [ht6, hp6]
          have hop6 : ((origOf 48 t [1, 8] ||| p) &&& 63) = (origOf 48 t [1, 8] ||| p) := by
            have ht_le : t ≤ 48 := by have := Nat.and_le_right (n := t) (m := 48); rwa [htf] at this
            have hp_le : p ≤ 6 := by have := Nat.and_le_right (n := p) (m := 6); rwa [hpz] at this
            have : ∀ a ≤ 48, ∀ b ≤ 6, ((origOf 48 a [1, 8] ||| b) &&& 63) = (origOf 48 a [1, 8] ||| b) := by decide
            exact this t ht_le p hp_le
          rw [hlift_eq s1.1 s1.2 6 [2] 21 _ _ (by decide) htp6 hop6]
          simp only [evalMaskList_pair, Function.comp_apply]
          have heq := execOneStep_copyEq_zero μ V₀ 4 [1, 8] 6 t p (by decide) (by decide) ht htf hpz (by decide)
          dsimp only [s1] at heq ⊢
          rw [show ((1 <<< [1, 8].length - 1) <<< 4) = 48 by decide] at heq
          push_cast; linarith
      | succ s' =>
        cases s' with
        | zero =>
          simp only [listGet?, Option.some.injEq, Prod.mk.injEq] at hget
          rcases hget with ⟨rfl, rfl, rfl, rfl⟩
          constructor
          · simp only [evalMaskList_cmi, Function.comp_apply]
            exact execOneStep_ci_zero s1.1 s1.2 6 [2] 21 (by decide) (by decide)
          · intro t p ht htf hpz
            simp only [evalMaskList_pair, Function.comp_apply]
            have heq := execOneStep_copyEq_zero s1.1 s1.2 6 [2] 21 t p (by decide) (by decide) ht htf hpz (by decide)
            dsimp only [s2] at heq ⊢
            rw [show ((1 <<< [2].length - 1) <<< 6) = 64 by decide] at heq
            push_cast; linarith
        | succ _ => simp [listGet?] at hget
  · -- Case 2: e3Recipe = [([1, 8], 6), ([2], 21), ([64], 19)]
    have hst : steps = [(48, 15, 6, [1, 8]), (64, 63, 21, [2]), (128, 127, 19, [64])] ∧ allMask = 255 := by
      have hcomp : stepInfo e3Recipe = ([(48, 15, 6, [1, 8]), (64, 63, 21, [2]), (128, 127, 19, [64])], 255) := by decide
      rw [hcomp] at hinfo; cases hinfo; exact ⟨rfl, rfl⟩
    rcases hst with ⟨rfl, rfl⟩
    let s1 := execOneStep μ V₀ 4 [1, 8] 6
    let s2 := execOneStep s1.1 s1.2 6 [2] 21
    let s3 := execOneStep s2.1 s2.2 7 [64] 19
    refine ⟨((Ω × Ω) × (Ω × Ω)) × ((Ω × Ω) × (Ω × Ω)), inferInstance, s3.1, s3.2, ?_, hcheck_atoms s3.1 s3.2 ?_⟩
    · intro m hm
      have hm4 : (m &&& 15) = m := (by decide : ∀ k < 16, (k &&& 15) = k) m hm
      have hm6 : (m &&& 63) = m := (by decide : ∀ k < 16, (k &&& 63) = k) m hm
      have hm7 : (m &&& 127) = m := (by decide : ∀ k < 16, (k &&& 127) = k) m hm
      have h3 := FinProb.H_eq_of_sameLaw (execOneStep_old_sameLaw s2.1 s2.2 7 [64] 19 m (maskBits_lt_of_and m 7 hm7 (by decide)))
      have h2 := FinProb.H_eq_of_sameLaw (execOneStep_old_sameLaw s1.1 s1.2 6 [2] 21 m (maskBits_lt_of_and m 6 hm6 (by decide)))
      have h1 := FinProb.H_eq_of_sameLaw (execOneStep_old_sameLaw μ V₀ 4 [1, 8] 6 m (maskBits_lt_of_and m 4 hm4 (by decide)))
      exact h3.trans (h2.trans h1)
    · intro s fresh old z srcs hget
      cases s with
      | zero =>
        simp only [listGet?, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl, rfl, rfl⟩
        constructor
        · rw [hlift_cmi s2.1 s2.2 7 [64] 19 48 15 6 (by decide) (by decide) (by decide) (by decide)]
          rw [hlift_cmi s1.1 s1.2 6 [2] 21 48 15 6 (by decide) (by decide) (by decide) (by decide)]
          simp only [evalMaskList_cmi, Function.comp_apply]
          exact execOneStep_ci_zero μ V₀ 4 [1, 8] 6 (by decide) (by decide)
        · intro t p ht htf hpz
          have ht_le : t ≤ 48 := by have := Nat.and_le_right (n := t) (m := 48); rwa [htf] at this
          have hp_le : p ≤ 6 := by have := Nat.and_le_right (n := p) (m := 6); rwa [hpz] at this
          have htp7 : ((t ||| p) &&& 127) = (t ||| p) := (by decide : ∀ a ≤ 48, ∀ b ≤ 6, ((a ||| b) &&& 127) = (a ||| b)) t ht_le p hp_le
          have hop7 : ((origOf 48 t [1, 8] ||| p) &&& 127) = (origOf 48 t [1, 8] ||| p) := (by decide : ∀ a ≤ 48, ∀ b ≤ 6, ((origOf 48 a [1, 8] ||| b) &&& 127) = (origOf 48 a [1, 8] ||| b)) t ht_le p hp_le
          have htp6 : ((t ||| p) &&& 63) = (t ||| p) := (by decide : ∀ a ≤ 48, ∀ b ≤ 6, ((a ||| b) &&& 63) = (a ||| b)) t ht_le p hp_le
          have hop6 : ((origOf 48 t [1, 8] ||| p) &&& 63) = (origOf 48 t [1, 8] ||| p) := (by decide : ∀ a ≤ 48, ∀ b ≤ 6, ((origOf 48 a [1, 8] ||| b) &&& 63) = (origOf 48 a [1, 8] ||| b)) t ht_le p hp_le
          rw [hlift_eq s2.1 s2.2 7 [64] 19 _ _ (by decide) htp7 hop7]
          rw [hlift_eq s1.1 s1.2 6 [2] 21 _ _ (by decide) htp6 hop6]
          simp only [evalMaskList_pair, Function.comp_apply]
          have heq := execOneStep_copyEq_zero μ V₀ 4 [1, 8] 6 t p (by decide) (by decide) ht htf hpz (by decide)
          dsimp only [s1] at heq ⊢
          rw [show ((1 <<< [1, 8].length - 1) <<< 4) = 48 by decide] at heq
          push_cast; linarith
      | succ s' =>
        cases s' with
        | zero =>
          simp only [listGet?, Option.some.injEq, Prod.mk.injEq] at hget
          rcases hget with ⟨rfl, rfl, rfl, rfl⟩
          constructor
          · rw [hlift_cmi s2.1 s2.2 7 [64] 19 64 63 21 (by decide) (by decide) (by decide) (by decide)]
            simp only [evalMaskList_cmi, Function.comp_apply]
            exact execOneStep_ci_zero s1.1 s1.2 6 [2] 21 (by decide) (by decide)
          · intro t p ht htf hpz
            have ht_le : t ≤ 64 := by have := Nat.and_le_right (n := t) (m := 64); rwa [htf] at this
            have hp_le : p ≤ 21 := by have := Nat.and_le_right (n := p) (m := 21); rwa [hpz] at this
            have htp7 : ((t ||| p) &&& 127) = (t ||| p) := (by decide : ∀ a ≤ 64, ∀ b ≤ 21, ((a ||| b) &&& 127) = (a ||| b)) t ht_le p hp_le
            have hop7 : ((origOf 64 t [2] ||| p) &&& 127) = (origOf 64 t [2] ||| p) := (by decide : ∀ a ≤ 64, ∀ b ≤ 21, ((origOf 64 a [2] ||| b) &&& 127) = (origOf 64 a [2] ||| b)) t ht_le p hp_le
            rw [hlift_eq s2.1 s2.2 7 [64] 19 _ _ (by decide) htp7 hop7]
            simp only [evalMaskList_pair, Function.comp_apply]
            have heq := execOneStep_copyEq_zero s1.1 s1.2 6 [2] 21 t p (by decide) (by decide) ht htf hpz (by decide)
            dsimp only [s2] at heq ⊢
            rw [show ((1 <<< [2].length - 1) <<< 6) = 64 by decide] at heq
            push_cast; linarith
        | succ s'' =>
          cases s'' with
          | zero =>
            simp only [listGet?, Option.some.injEq, Prod.mk.injEq] at hget
            rcases hget with ⟨rfl, rfl, rfl, rfl⟩
            constructor
            · simp only [evalMaskList_cmi, Function.comp_apply]
              exact execOneStep_ci_zero s2.1 s2.2 7 [64] 19 (by decide) (by decide)
            · intro t p ht htf hpz
              simp only [evalMaskList_pair, Function.comp_apply]
              have heq := execOneStep_copyEq_zero s2.1 s2.2 7 [64] 19 t p (by decide) (by decide) ht htf hpz (by decide)
              dsimp only [s3] at heq ⊢
              rw [show ((1 <<< [64].length - 1) <<< 7) = 128 by decide] at heq
              push_cast; linarith
          | succ _ => simp [listGet?] at hget
  · -- Case 3: ekStepRecipe = [([1], 6)]
    have hst : steps = [(16, 15, 6, [1])] ∧ allMask = 31 := by
      have hcomp : stepInfo ekStepRecipe = ([(16, 15, 6, [1])], 31) := by decide
      rw [hcomp] at hinfo; cases hinfo; exact ⟨rfl, rfl⟩
    rcases hst with ⟨rfl, rfl⟩
    let s1 := execOneStep μ V₀ 4 [1] 6
    refine ⟨Ω × Ω, inferInstance, s1.1, s1.2, ?_, hcheck_atoms s1.1 s1.2 ?_⟩
    · intro m hm
      have hm4 : (m &&& 15) = m := (by decide : ∀ k < 16, (k &&& 15) = k) m hm
      exact FinProb.H_eq_of_sameLaw (execOneStep_old_sameLaw μ V₀ 4 [1] 6 m (maskBits_lt_of_and m 4 hm4 (by decide)))
    · intro s fresh old z srcs hget
      cases s with
      | zero =>
        simp only [listGet?, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl, rfl, rfl⟩
        constructor
        · simp only [evalMaskList_cmi, Function.comp_apply]
          exact execOneStep_ci_zero μ V₀ 4 [1] 6 (by decide) (by decide)
        · intro t p ht htf hpz
          simp only [evalMaskList_pair, Function.comp_apply]
          have heq := execOneStep_copyEq_zero μ V₀ 4 [1] 6 t p (by decide) (by decide) ht htf hpz (by decide)
          dsimp only [s1] at heq ⊢
          rw [show ((1 <<< [1].length - 1) <<< 4) = 16 by decide] at heq
          push_cast; linarith
      | succ _ => simp [listGet?] at hget

/-! ## Generic Soundness of `evalScaledTerms` -> `DFZ1` & `E_3` -/

lemma evalScaledTerms_nonneg {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (V₀ : Nat → Ω → α)
    (recipe : List (List Nat × Nat)) (terms : List (CopyAtom × Int))
    (scale : Int) (target : List (Nat × Int))
    (hrec : recipe = dfzRecipe ∨ recipe = e3Recipe ∨ recipe = ekStepRecipe)
    (hscale : 0 < scale)
    (htgt_lt : ∀ kv ∈ target, kv.1 < 16)
    (heval : evalScaledTerms recipe terms = some (normalizeTarget scale target)) :
    0 ≤ evalMaskList (FinProb.H μ ∘ proj V₀) target := by
  rcases hinfo : stepInfo recipe with ⟨steps, allMask⟩
  rcases exists_recipe_space μ V₀ recipe steps allMask hinfo hrec with ⟨Ω', inst, μ', V', hpres, hatoms⟩
  let h' : Nat → ℝ := @FinProb.H Ω' (List α) inst μ' ∘ proj V'
  have hh'0 : h' 0 = 0 := @H_proj_zero Ω' α inst μ' V'
  -- Induction on evalScaledTerms.go:
  have hgo : ∀ (rem : List (CopyAtom × Int)) (acc res : List (Nat × Int)),
      evalScaledTerms.go steps allMask rem acc = some res →
      0 ≤ evalMaskList h' acc →
      0 ≤ evalMaskList h' res := by
    intro rem
    induction rem with
    | nil =>
      intro acc res h1 hacc
      simp only [evalScaledTerms.go, Option.some.injEq] at h1
      rwa [← h1]
    | cons aw rest ih =>
      obtain ⟨atom, w⟩ := aw
      intro acc res h1 hacc
      simp only [evalScaledTerms.go] at h1
      cases ha : evalCopyAtom steps allMask atom with
      | none => rw [ha] at h1; cases h1
      | some ik =>
        obtain ⟨isIneq, kvs⟩ := ik
        rw [ha] at h1; dsimp only at h1
        split_ifs at h1 with hbad
        refine ih _ res h1 ?_
        rw [evalMaskList_foldl_add h' hh'0 w kvs acc]
        have hval := hatoms atom isIneq kvs ha
        cases isIneq
        · simp only [Bool.false_eq_true, ↓reduceIte] at hval
          rw [hval, mul_zero, add_zero]; exact hacc
        · simp only [↓reduceIte] at hval
          have hw_pos : 0 < w := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, true_and, not_or, not_le] at hbad
            exact hbad.2
          have hw_r : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_of_lt hw_pos
          nlinarith
  have heval' : evalScaledTerms.go steps allMask terms [] = some (normalizeTarget scale target) := by
    simpa [evalScaledTerms, hinfo] using heval
  have hnn : 0 ≤ evalMaskList h' (normalizeTarget scale target) :=
    hgo terms [] _ heval' (by simp [evalMaskList])
  rw [evalMaskList_normalizeTarget h' hh'0 scale target] at hnn
  have hscale_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have htarget_nonneg : 0 ≤ evalMaskList h' target := nonneg_of_mul_nonneg_right hnn hscale_pos
  have heq_target : evalMaskList h' target = evalMaskList (FinProb.H μ ∘ proj V₀) target := by
    have hgen : ∀ (l : List (Nat × Int)), (∀ kv ∈ l, kv.1 < 16) →
        evalMaskList h' l = evalMaskList (FinProb.H μ ∘ proj V₀) l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        rw [evalMaskList_cons, evalMaskList_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        simp only [h', Function.comp_apply]
        rw [hpres kv.1 (hl kv (List.mem_cons_self))]
    exact hgen target htgt_lt
  linarith

/-- Build a `Nat → Ω → α` family from 4 explicit variables `(X₀, X₁, X₂, X₃)`. -/
def pack4 {Ω α : Type*} (X₀ X₁ X₂ X₃ : Ω → α) : Nat → Ω → α
  | 0 => X₀
  | 1 => X₁
  | 2 => X₂
  | 3 => X₃
  | _ => X₀

/-- Soundness of `DFZ1` for ALL finite discrete random variables `(X₀, X₁, X₂, X₃)`. -/
theorem dfz1_sound {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (X₀ X₁ X₂ X₃ : Ω → α) :
    0 ≤ evalMaskList (FinProb.H μ ∘ proj (pack4 X₀ X₁ X₂ X₃)) dfz1Target :=
  evalScaledTerms_nonneg μ (pack4 X₀ X₁ X₂ X₃) dfzRecipe dfz1ProofTerms 2 dfz1Target
    (Or.inl rfl) (by decide) (by decide) dfz1_copy_proof_valid

/-- Base case `E_3` soundness for ALL finite discrete random variables `(X₀, X₁, X₂, X₃)`. -/
theorem matus_E3_sound {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (X₀ X₁ X₂ X₃ : Ω → α) :
    0 ≤ evalMaskList (FinProb.H μ ∘ proj (pack4 X₀ X₁ X₂ X₃)) (ekCutList 3) := by
  have heq : ekCutList 3 = e3Target := by decide
  rw [heq]
  exact evalScaledTerms_nonneg μ (pack4 X₀ X₁ X₂ X₃) e3Recipe e3ProofTerms 2 e3Target
    (Or.inr (Or.inl rfl)) (by decide) (by decide) matus_E3_copy_proof_valid

/-! ## Inductive Step Soundness (`E_k` for ALL `k ≥ 3`) -/

def evalPoly2 (k : Nat) (p : Poly2) : Int :=
  p.c2 * (k : Int) * (k : Int) + p.c1 * (k : Int) + p.c0

def evalMaskPoly (k : Nat) (h : Nat → ℝ) (kvs : List (Nat × Poly2)) : ℝ :=
  kvs.foldl (fun acc kv => acc + (evalPoly2 k kv.2 : ℝ) * h kv.1) 0

lemma foldl_evalPoly_shift (k : Nat) (h : Nat → ℝ) (kvs : List (Nat × Poly2)) (init : ℝ) :
    kvs.foldl (fun acc kv => acc + (evalPoly2 k kv.2 : ℝ) * h kv.1) init = init + evalMaskPoly k h kvs := by
  induction kvs generalizing init with
  | nil => simp [evalMaskPoly]
  | cons kv rest ih =>
    simp only [evalMaskPoly, List.foldl_cons, zero_add] at ih ⊢
    rw [ih (init + (evalPoly2 k kv.2 : ℝ) * h kv.1), ih ((evalPoly2 k kv.2 : ℝ) * h kv.1)]
    ring

lemma evalMaskPoly_cons (k : Nat) (h : Nat → ℝ) (kv : Nat × Poly2) (rest : List (Nat × Poly2)) :
    evalMaskPoly k h (kv :: rest) = (evalPoly2 k kv.2 : ℝ) * h kv.1 + evalMaskPoly k h rest := by
  simp only [evalMaskPoly, List.foldl_cons, zero_add]
  exact foldl_evalPoly_shift k h rest _

lemma evalPoly2_add (k : Nat) (p q : Poly2) :
    evalPoly2 k (polyAdd p q) = evalPoly2 k p + evalPoly2 k q := by
  simp only [evalPoly2, polyAdd]; ring

lemma evalPoly2_scale (k : Nat) (s : Int) (p : Poly2) :
    evalPoly2 k (polyScale s p) = s * evalPoly2 k p := by
  simp only [evalPoly2, polyScale]; ring

lemma evalPoly2_zero_of_isZero (k : Nat) (p : Poly2) (hp : polyIsZero p = true) :
    evalPoly2 k p = 0 := by
  simp only [polyIsZero, Bool.and_eq_true, beq_iff_eq] at hp
  simp [evalPoly2, hp.1.1, hp.1.2, hp.2]

lemma evalMaskPoly_addMaskPoly (k : Nat) (h : Nat → ℝ) (h0 : h 0 = 0)
    (m : Nat) (p : Poly2) (acc : List (Nat × Poly2)) :
    evalMaskPoly k h (addMaskPoly m p acc) = evalMaskPoly k h acc + (evalPoly2 k p : ℝ) * h m := by
  unfold addMaskPoly
  by_cases hm0 : m == 0
  · have hm : m = 0 := eq_of_beq hm0
    simp [hm, h0]
  · by_cases hp0 : polyIsZero p = true
    · simp [hm0, hp0, evalPoly2_zero_of_isZero k p hp0]
    · simp only [hm0, hp0, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      induction acc with
      | nil => simp [addMaskPoly.go, evalMaskPoly]
      | cons kv rest ih =>
        obtain ⟨k', cur⟩ := kv
        simp only [addMaskPoly.go]
        by_cases hkm : k' == m
        · have hk' : k' = m := eq_of_beq hkm
          subst hk'
          simp only [hkm, ↓reduceIte]
          by_cases hnp : polyIsZero (polyAdd cur p) = true
          · simp only [hnp, ↓reduceIte]
            rw [evalMaskPoly_cons]; dsimp only
            have hz : evalPoly2 k cur + evalPoly2 k p = 0 := by
              rw [← evalPoly2_add]; exact evalPoly2_zero_of_isZero k _ hnp
            have hzr : (evalPoly2 k cur : ℝ) + (evalPoly2 k p : ℝ) = 0 := by exact_mod_cast hz
            have hprod0 : (evalPoly2 k cur : ℝ) * h k' + (evalPoly2 k p : ℝ) * h k' = 0 := by
              linear_combination hzr * h k'
            linarith
          · simp only [hnp, Bool.false_eq_true, ↓reduceIte]
            rw [evalMaskPoly_cons, evalMaskPoly_cons, evalPoly2_add]; dsimp only
            push_cast; ring
        · simp only [hkm, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : m < k'
          · simp only [hlt, ↓reduceIte]
            rw [evalMaskPoly_cons, evalMaskPoly_cons]; dsimp only; ring
          · simp only [hlt, ↓reduceIte]
            rw [evalMaskPoly_cons, evalMaskPoly_cons, ih]; dsimp only; ring

lemma evalMaskPoly_foldl_cmi (k : Nat) (h : Nat → ℝ) (h0 : h 0 = 0)
    (a b c : Nat) (s : Int) (p : Poly2) (acc : List (Nat × Poly2)) :
    evalMaskPoly k h ((cmiTerms a b c).foldl (fun st (m, sg) => addMaskPoly m (polyScale (sg * s) p) st) acc) =
      evalMaskPoly k h acc + (s : ℝ) * (evalPoly2 k p : ℝ) * evalMaskList h (cmiTerms a b c) := by
  unfold cmiTerms
  simp only [List.foldl_cons, List.foldl_nil]
  rw [evalMaskPoly_addMaskPoly k h h0, evalMaskPoly_addMaskPoly k h h0,
      evalMaskPoly_addMaskPoly k h h0, evalMaskPoly_addMaskPoly k h h0,
      evalMaskList_cons, evalMaskList_cons, evalMaskList_cons, evalMaskList_cons]
  simp only [evalPoly2_scale, evalMaskList, List.foldl_nil, add_zero]
  push_cast; ring

lemma evalMaskList_ekCutList (h : Nat → ℝ) (h0 : h 0 = 0) (k : Nat) :
    let ki : ℝ := (k : ℝ)
    let ell : ℝ := ki * (ki + 1) / 2 - 1
    evalMaskList h (ekCutList k) =
      (-ki) * evalMaskList h (cmiTerms 1 2 0) +
      (ki + ell) * evalMaskList h (cmiTerms 1 2 4) +
      ell * evalMaskList h (cmiTerms 1 4 2) +
      evalMaskList h (cmiTerms 2 4 1) +
      ki * evalMaskList h (cmiTerms 1 2 8) +
      ki * evalMaskList h (cmiTerms 4 8 0) := by
  intro ki ell
  have hell_even : (2 : Int) ∣ ((k : Int) * ((k : Int) + 1)) := by
    rcases Int.even_or_odd (k : Int) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * ((k : Int) + 1), by rw [hr]; ring⟩
    · exact ⟨(k : Int) * (r + 1), by rw [hr]; ring⟩
  have hell_cast : ((((k : Int) * ((k : Int) + 1)) / 2 - 1 : Int) : ℝ) = ell := by
    obtain ⟨q, hq⟩ := hell_even
    have hdiv : ((k : Int) * ((k : Int) + 1)) / 2 = q := by rw [hq]; omega
    rw [hdiv]
    have hqr : (k : ℝ) * ((k : ℝ) + 1) = 2 * (q : ℝ) := by exact_mod_cast hq
    simp only [ell, ki]; push_cast; linarith
  unfold ekCutList
  dsimp only
  rw [evalMaskList_foldl_add h h0, evalMaskList_foldl_add h h0, evalMaskList_foldl_add h h0,
      evalMaskList_foldl_add h h0, evalMaskList_foldl_add h h0, evalMaskList_foldl_add h h0]
  simp only [evalMaskList, List.foldl_nil, zero_add]
  have h1 : (((k : Int) + (((k : Int) * ((k : Int) + 1)) / 2 - 1) : Int) : ℝ) = ki + ell := by
    rw [Int.cast_add, hell_cast]; simp [ki]
  rw [h1, hell_cast]
  push_cast; ring

local instance : DecidableEq Poly2 := fun ⟨a2, a1, a0⟩ ⟨b2, b1, b0⟩ =>
  if h2 : a2 = b2 then
    if h1 : a1 = b1 then
      if h0 : a0 = b0 then isTrue (by rw [h2, h1, h0])
      else isFalse (by intro h; cases h; exact h0 rfl)
    else isFalse (by intro h; cases h; exact h1 rfl)
  else isFalse (by intro h; cases h; exact h2 rfl)

/-- Soundness of Matúš `E_k` for ALL `k ≥ 3` and ALL finite discrete random variables `(X₀, X₁, X₂, X₃)`. -/
theorem matus_Ek_sound : ∀ (k : Nat), 3 ≤ k →
    ∀ {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (X₀ X₁ X₂ X₃ : Ω → α),
      0 ≤ evalMaskList (FinProb.H μ ∘ proj (pack4 X₀ X₁ X₂ X₃)) (ekCutList k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro Ω α _ μ X₀ X₁ X₂ X₃
    exact matus_E3_sound μ X₀ X₁ X₂ X₃
  | succ m hm ih =>
    intro Ω α _ μ X₀ X₁ X₂ X₃
    -- Step from m (≥ 3) to k = m + 1 (≥ 4) via ekStepRecipe = [([1], 6)]!
    let k := m + 1
    have hk4 : 4 ≤ k := Nat.succ_le_succ hm
    rcases hinfo : stepInfo ekStepRecipe with ⟨steps, allMask⟩
    rcases exists_recipe_space μ (pack4 X₀ X₁ X₂ X₃) ekStepRecipe steps allMask hinfo (Or.inr (Or.inr rfl)) with
      ⟨Ω', inst, μ', V', hpres, hatoms⟩
    let h' : Nat → ℝ := @FinProb.H Ω' (List α) inst μ' ∘ proj V'
    have hh'0 : h' 0 = 0 := @H_proj_zero Ω' α inst μ' V'
    -- Directly evaluate checkEkStep.go on the concrete ekStepRecipe parameters!
    have hst : steps = [(16, 15, 6, [1])] ∧ allMask = 31 := by
      have hcomp : stepInfo ekStepRecipe = ([(16, 15, 6, [1])], 31) := by decide
      rw [hcomp] at hinfo; cases hinfo; exact ⟨rfl, rfl⟩
    have hgo_res : checkEkStep.go steps allMask ekStepTerms [] = some (ekSymbolicTarget 2) := by
      rw [hst.1, hst.2]; decide
    -- Prove 0 ≤ evalMaskPoly k h' res by induction on checkEkStep.go!
    have hgo_nn : ∀ (rem : List (CopyAtom × Int × Int × Int)) (acc out : List (Nat × Poly2)),
        checkEkStep.go steps allMask rem acc = some out →
        0 ≤ evalMaskPoly k h' acc →
        0 ≤ evalMaskPoly k h' out := by
      intro rem
      induction rem with
      | nil =>
        intro acc out h1 hacc
        simp only [checkEkStep.go, Option.some.injEq] at h1
        rwa [← h1]
      | cons entry rest ih2 =>
        obtain ⟨atom, c2, c1, c0⟩ := entry
        intro acc out h1 hacc
        simp only [checkEkStep.go] at h1
        cases ha : evalCopyAtom steps allMask atom with
        | none => rw [ha] at h1; cases h1
        | some ik =>
          obtain ⟨isIneq, kvs⟩ := ik
          rw [ha] at h1; dsimp only at h1
          split_ifs at h1 with hbad
          refine ih2 _ out h1 ?_
          have hfold : ∀ (l : List (Nat × Int)) (a0 : List (Nat × Poly2)),
              evalMaskPoly k h' (l.foldl (fun a (mm, sg) => addMaskPoly mm (polyScale sg ⟨c2, c1, c0⟩) a) a0) =
              evalMaskPoly k h' a0 + (evalPoly2 k ⟨c2, c1, c0⟩ : ℝ) * evalMaskList h' l := by
            intro l
            induction l with
            | nil => intro a0; simp [evalMaskList]
            | cons ms lr ihl =>
              intro a0
              simp only [List.foldl_cons]
              rw [ihl, evalMaskPoly_addMaskPoly k h' hh'0, evalPoly2_scale, evalMaskList_cons]
              push_cast; ring
          rw [hfold kvs acc]
          have hval := hatoms atom isIneq kvs ha
          cases isIneq
          · simp only [Bool.false_eq_true, ↓reduceIte] at hval
            rw [hval, mul_zero, add_zero]; exact hacc
          · simp only [↓reduceIte] at hval
            simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not, not_or, not_not] at hbad
            have hpos_i : 0 < evalPoly2 k ⟨c2, c1, c0⟩ :=
              quad_pos_of_nonneg c2 c1 c0 k hk4 hbad.1.1 hbad.1.2 hbad.2
            have hpos_r : (0 : ℝ) ≤ (evalPoly2 k ⟨c2, c1, c0⟩ : ℝ) := by exact_mod_cast le_of_lt hpos_i
            nlinarith
    have hnn_sym : 0 ≤ evalMaskPoly k h' (ekSymbolicTarget 2) :=
      hgo_nn ekStepTerms [] (ekSymbolicTarget 2) hgo_res (by simp [evalMaskPoly])
    -- Relate evalMaskPoly k h' (ekSymbolicTarget 2) to 2 * E_k(1,2,4,8) - 2 * E_m(17,18,20,8)!
    have hsym_val : evalMaskPoly k h' (ekSymbolicTarget 2) =
        2 * evalMaskList h' (ekCutList k) -
        2 * evalMaskList (fun mask => h' (
          (if (mask &&& 1) != 0 then 17 else 0) |||
          (if (mask &&& 2) != 0 then 18 else 0) |||
          (if (mask &&& 4) != 0 then 20 else 0) |||
          (if (mask &&& 8) != 0 then 8 else 0))) (ekCutList m) := by
      let sub17 : Nat → Nat := fun mask =>
        (if (mask &&& 1) != 0 then 17 else 0) |||
        (if (mask &&& 2) != 0 then 18 else 0) |||
        (if (mask &&& 4) != 0 then 20 else 0) |||
        (if (mask &&& 8) != 0 then 8 else 0)
      have hsub0 : h' (sub17 0) = 0 := by simpa [sub17] using hh'0
      rw [evalMaskList_ekCutList h' hh'0 k, evalMaskList_ekCutList (fun x => h' (sub17 x)) hsub0 m]
      unfold ekSymbolicTarget
      dsimp only
      rw [evalMaskPoly_foldl_cmi k h' hh'0, evalMaskPoly_foldl_cmi k h' hh'0,
          evalMaskPoly_foldl_cmi k h' hh'0, evalMaskPoly_foldl_cmi k h' hh'0,
          evalMaskPoly_foldl_cmi k h' hh'0, evalMaskPoly_foldl_cmi k h' hh'0,
          evalMaskPoly_foldl_cmi k h' hh'0, evalMaskPoly_foldl_cmi k h' hh'0,
          evalMaskPoly_foldl_cmi k h' hh'0, evalMaskPoly_foldl_cmi k h' hh'0,
          evalMaskPoly_foldl_cmi k h' hh'0, evalMaskPoly_foldl_cmi k h' hh'0]
      simp only [evalMaskPoly, List.foldl_nil, zero_add, evalPoly2]
      have hc1 : evalMaskList (fun x => h' (sub17 x)) (cmiTerms 1 2 0) = evalMaskList h' (cmiTerms 17 18 0) := by
        simp [cmiTerms, evalMaskList, sub17]
      have hc2 : evalMaskList (fun x => h' (sub17 x)) (cmiTerms 1 2 4) = evalMaskList h' (cmiTerms 17 18 20) := by
        simp [cmiTerms, evalMaskList, sub17]
      have hc3 : evalMaskList (fun x => h' (sub17 x)) (cmiTerms 1 4 2) = evalMaskList h' (cmiTerms 17 20 18) := by
        simp [cmiTerms, evalMaskList, sub17]
      have hc4 : evalMaskList (fun x => h' (sub17 x)) (cmiTerms 2 4 1) = evalMaskList h' (cmiTerms 18 20 17) := by
        simp [cmiTerms, evalMaskList, sub17]
      have hc5 : evalMaskList (fun x => h' (sub17 x)) (cmiTerms 1 2 8) = evalMaskList h' (cmiTerms 17 18 8) := by
        simp [cmiTerms, evalMaskList, sub17]
      have hc6 : evalMaskList (fun x => h' (sub17 x)) (cmiTerms 4 8 0) = evalMaskList h' (cmiTerms 20 8 0) := by
        simp [cmiTerms, evalMaskList, sub17]
      rw [hc1, hc2, hc3, hc4, hc5, hc6]
      have hk_eq : (k : ℝ) = (m : ℝ) + 1 := by simp [k]
      push_cast; rw [hk_eq]; ring
    -- Apply IH to the 4 composite random variables (proj V' 17, proj V' 18, proj V' 20, proj V' 8) on μ'!
    have hih_m := @ih Ω' (List α) inst μ' (proj V' 17) (proj V' 18) (proj V' 20) (proj V' 8)
    have hih_eq : ∀ mask < 16,
        @FinProb.H Ω' (List (List α)) inst μ' (proj (pack4 (proj V' 17) (proj V' 18) (proj V' 20) (proj V' 8)) mask) =
        h' ((if (mask &&& 1) != 0 then 17 else 0) |||
            (if (mask &&& 2) != 0 then 18 else 0) |||
            (if (mask &&& 4) != 0 then 20 else 0) |||
            (if (mask &&& 8) != 0 then 8 else 0)) := by
      intro mask hmask
      refine @FinProb.H_eq_of_supp_equiv Ω' (List (List α)) (List α) inst μ' _ _ ?_ ?_
      · intro ω₁ ω₂ _ _ heq
        rw [proj_eq_iff] at heq ⊢
        intro bit hbit
        have hcase : ((List.range 16).all fun msk =>
            (maskBits ((if (msk &&& 1) != 0 then 17 else 0) |||
              (if (msk &&& 2) != 0 then 18 else 0) |||
              (if (msk &&& 4) != 0 then 20 else 0) |||
              (if (msk &&& 8) != 0 then 8 else 0))).all fun b =>
              ((maskBits msk).contains 0 && (maskBits 17).contains b) ||
              ((maskBits msk).contains 1 && (maskBits 18).contains b) ||
              ((maskBits msk).contains 2 && (maskBits 20).contains b) ||
              ((maskBits msk).contains 3 && (maskBits 8).contains b)) = true := by decide
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcase
        rcases hcase mask hmask bit hbit with ((⟨h0, hb⟩ | ⟨h1, hb⟩) | ⟨h2, hb⟩) | ⟨h3, hb⟩
        · exact (proj_eq_iff V' 17 ω₁ ω₂).mp (heq 0 h0) bit hb
        · exact (proj_eq_iff V' 18 ω₁ ω₂).mp (heq 1 h1) bit hb
        · exact (proj_eq_iff V' 20 ω₁ ω₂).mp (heq 2 h2) bit hb
        · exact (proj_eq_iff V' 8 ω₁ ω₂).mp (heq 3 h3) bit hb
      · intro ω₁ ω₂ _ _ heq
        rw [proj_eq_iff] at heq ⊢
        intro idx hidx
        have hcase : ((List.range 16).all fun msk =>
            let sub := (if (msk &&& 1) != 0 then 17 else 0) |||
              (if (msk &&& 2) != 0 then 18 else 0) |||
              (if (msk &&& 4) != 0 then 20 else 0) |||
              (if (msk &&& 8) != 0 then 8 else 0)
            (maskBits msk).all fun i =>
              (i == 0 && (maskBits 17).all fun b => (maskBits sub).contains b) ||
              (i == 1 && (maskBits 18).all fun b => (maskBits sub).contains b) ||
              (i == 2 && (maskBits 20).all fun b => (maskBits sub).contains b) ||
              (i == 3 && (maskBits 8).all fun b => (maskBits sub).contains b)) = true := by decide
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hcase
        rcases hcase mask hmask idx hidx with ((⟨rfl, hb⟩ | ⟨rfl, hb⟩) | ⟨rfl, hb⟩) | ⟨rfl, hb⟩
        · exact (proj_eq_iff V' 17 ω₁ ω₂).mpr fun b hbm => heq b (hb b hbm)
        · exact (proj_eq_iff V' 18 ω₁ ω₂).mpr fun b hbm => heq b (hb b hbm)
        · exact (proj_eq_iff V' 20 ω₁ ω₂).mpr fun b hbm => heq b (hb b hbm)
        · exact (proj_eq_iff V' 8 ω₁ ω₂).mpr fun b hbm => heq b (hb b hbm)
    have hek_lt16 : ∀ (n : Nat) (kv : Nat × Int), kv ∈ ekCutList n → kv.1 < 16 := by
      intro n
      have hadd_lt : ∀ (m0 : Nat) (v0 : Int) (acc : List (Nat × Int)), m0 < 16 →
          (∀ x ∈ acc, x.1 < 16) → ∀ x ∈ addMaskInt m0 v0 acc, x.1 < 16 := by
        intro m0 v0 acc hm0 hacc
        unfold addMaskInt
        split_ifs
        · exact hacc
        · induction acc with
          | nil => intro x hx; simp [addMaskInt.go] at hx; rw [hx]; exact hm0
          | cons kv rest ihr =>
            intro x hx
            simp only [addMaskInt.go] at hx
            split_ifs at hx
            · exact hacc x (List.mem_cons_of_mem _ hx)
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hacc kv List.mem_cons_self
              · exact hacc x (List.mem_cons_of_mem _ hx')
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hm0
              · exact hacc x hx'
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hacc kv List.mem_cons_self
              · exact ihr (fun y hy => hacc y (List.mem_cons_of_mem _ hy)) x hx'
      have hfold_lt : ∀ (a b c : Nat) (s : Int) (acc : List (Nat × Int)),
          a < 16 → b < 16 → c < 16 → (∀ x ∈ acc, x.1 < 16) →
          ∀ x ∈ (cmiTerms a b c).foldl (fun st (mm, sg) => addMaskInt mm (s * sg) st) acc, x.1 < 16 := by
        intro a b c s acc ha hb hc hacc
        have hor : ∀ u < 16, ∀ v < 16, (u ||| v) < 16 := by decide
        simp only [cmiTerms, List.foldl_cons, List.foldl_nil]
        exact hadd_lt _ _ _ (hor _ (hor _ ha _ hb) _ hc)
          (hadd_lt _ _ _ hc (hadd_lt _ _ _ (hor _ hb _ hc) (hadd_lt _ _ _ (hor _ ha _ hc) hacc)))
      unfold ekCutList; dsimp only
      exact hfold_lt 4 8 0 _ _ (by decide) (by decide) (by decide)
        (hfold_lt 1 2 8 _ _ (by decide) (by decide) (by decide)
        (hfold_lt 2 4 1 _ _ (by decide) (by decide) (by decide)
        (hfold_lt 1 4 2 _ _ (by decide) (by decide) (by decide)
        (hfold_lt 1 2 4 _ _ (by decide) (by decide) (by decide)
        (hfold_lt 1 2 0 _ _ (by decide) (by decide) (by decide) (fun _ h => nomatch h))))))
    have hsub_ih : evalMaskList (fun mask => h' (
        (if (mask &&& 1) != 0 then 17 else 0) |||
        (if (mask &&& 2) != 0 then 18 else 0) |||
        (if (mask &&& 4) != 0 then 20 else 0) |||
        (if (mask &&& 8) != 0 then 8 else 0))) (ekCutList m) =
        evalMaskList (@FinProb.H Ω' (List (List α)) inst μ' ∘ proj (pack4 (proj V' 17) (proj V' 18) (proj V' 20) (proj V' 8))) (ekCutList m) := by
      have hgen : ∀ (l : List (Nat × Int)), (∀ kv ∈ l, kv.1 < 16) →
          evalMaskList (fun mask => h' (
            (if (mask &&& 1) != 0 then 17 else 0) |||
            (if (mask &&& 2) != 0 then 18 else 0) |||
            (if (mask &&& 4) != 0 then 20 else 0) |||
            (if (mask &&& 8) != 0 then 8 else 0))) l =
          evalMaskList (@FinProb.H Ω' (List (List α)) inst μ' ∘ proj (pack4 (proj V' 17) (proj V' 18) (proj V' 20) (proj V' 8))) l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons kv rest ih3 =>
          rw [evalMaskList_cons, evalMaskList_cons, ih3 (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
          simp only [Function.comp_apply]
          rw [hih_eq kv.1 (hl kv List.mem_cons_self)]
      exact hgen (ekCutList m) (hek_lt16 m)
    have hpres_k : evalMaskList h' (ekCutList k) =
        evalMaskList (FinProb.H μ ∘ proj (pack4 X₀ X₁ X₂ X₃)) (ekCutList k) := by
      have hgen : ∀ (l : List (Nat × Int)), (∀ kv ∈ l, kv.1 < 16) →
          evalMaskList h' l = evalMaskList (FinProb.H μ ∘ proj (pack4 X₀ X₁ X₂ X₃)) l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons kv rest ih3 =>
          rw [evalMaskList_cons, evalMaskList_cons, ih3 (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
          simp only [h', Function.comp_apply]
          rw [hpres kv.1 (hl kv List.mem_cons_self)]
      exact hgen (ekCutList k) (hek_lt16 k)
    rw [hsym_val, hsub_ih, hpres_k] at hnn_sym
    linarith

end C3bPalomar
