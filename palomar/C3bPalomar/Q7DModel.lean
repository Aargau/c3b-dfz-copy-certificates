module

public import C3bPalomar.CopyLemma

/-!
# Soundness of the Q7D Tower, Symmetry Orbits, and Exact Rational `C_{3b}` Certificate

Constructs the 5-step conditional-copy Q7D probability space `μ₅` over an arbitrary
`AddCommGroup G` from any finite difference-injective pair `(X, Y)`, proves:
- Exact conditional independence `ciDef 0..4`;
- Exact law-invariance of all 5 guarded symmetries `applySym 0..4`;
- Difference-injectivity of all 13 vertex pairs `vertices`;
- Entropy invariance along every `FlatWitness`, `CanonEntry`, and `RawEntry`;
- Soundness of all 70 rows of `c3bRows`, exact residual cancellation, and symmetrization
  to the weighted all-abelian-groups entropy inequality:
  `14603869870143 * H(X - Y) ≤ 10025575483564 * (H(X) + H(Y)) + 6540859482080 * H(X + Y)`.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace C3bPalomar

/-! ## 7D Linear Forms on an Arbitrary `AddCommGroup G` -/

abbrev Tuple7 (G : Type*) := G × G × G × G × G × G × G

def evalVec7 {G : Type*} [AddCommGroup G] (r : Vec7) (g : Tuple7 G) : G :=
  let (a, b, c, d, t, w, z) := g
  r.v0 • a + r.v1 • b + r.v2 • c + r.v3 • d + r.v4 • t + r.v5 • w + r.v6 • z

def evalFlat {G : Type*} [AddCommGroup G] (f : List Vec7) (g : Tuple7 G) : List G :=
  f.map (fun r => evalVec7 r g)

lemma evalVec7_zero {G : Type*} [AddCommGroup G] (g : Tuple7 G) :
    evalVec7 vecZero g = 0 := by
  rcases g with ⟨a, b, c, d, t, w, z⟩
  simp [evalVec7, vecZero]

lemma evalVec7_add {G : Type*} [AddCommGroup G] (x y : Vec7) (g : Tuple7 G) :
    evalVec7 (vecAdd x y) g = evalVec7 x g + evalVec7 y g := by
  rcases g with ⟨a, b, c, d, t, w, z⟩
  simp only [evalVec7, vecAdd, add_zsmul]
  abel

lemma evalVec7_sub {G : Type*} [AddCommGroup G] (x y : Vec7) (g : Tuple7 G) :
    evalVec7 (vecSub x y) g = evalVec7 x g - evalVec7 y g := by
  rcases g with ⟨a, b, c, d, t, w, z⟩
  simp only [evalVec7, vecSub, sub_zsmul]
  abel

lemma evalVec7_scale {G : Type*} [AddCommGroup G] (k : Int) (x : Vec7) (g : Tuple7 G) :
    evalVec7 (vecScale k x) g = k • evalVec7 x g := by
  rcases g with ⟨a, b, c, d, t, w, z⟩
  simp only [evalVec7, vecScale, mul_zsmul, smul_add]

def evalLinComb {G : Type*} [AddCommGroup G] : List Int → List G → G
  | [], _ => 0
  | _, [] => 0
  | c :: cs, v :: vs => c • v + evalLinComb cs vs

lemma evalVec7_linComb {G : Type*} [AddCommGroup G] (cs : List Int) (vs : List Vec7) (g : Tuple7 G) :
    evalVec7 (linComb cs vs) g = evalLinComb cs (evalFlat vs g) := by
  induction cs generalizing vs with
  | nil => simp [linComb, evalLinComb, evalVec7_zero]
  | cons c cs ih =>
    cases vs with
    | nil => simp [linComb, evalFlat, evalLinComb, evalVec7_zero]
    | cons v vs =>
      simp only [linComb, evalFlat, List.map_cons, evalLinComb, evalVec7_add, evalVec7_scale]
      rw [ih vs]; rfl

/-- If `checkMatEq M basis target = true`, then `evalFlat target g` is a deterministic function of `evalFlat basis g`. -/
lemma evalFlat_eq_of_checkMatEq {G : Type*} [AddCommGroup G]
    (M : List (List Int)) (basis target : List Vec7)
    (hM : checkMatEq M basis target = true) (g₁ g₂ : Tuple7 G)
    (heq : evalFlat basis g₁ = evalFlat basis g₂) :
    evalFlat target g₁ = evalFlat target g₂ := by
  simp only [checkMatEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hM
  rcases hM with ⟨hlen, hall⟩
  have hgo : ∀ (ms : List (List Int)) (ts : List Vec7),
      ms.length = ts.length →
      (∀ p ∈ ms.zip ts, p.1.length = basis.length ∧ linComb p.1 basis = p.2) →
      evalFlat ts g₁ = evalFlat ts g₂ := by
    intro ms
    induction ms with
    | nil =>
      intro ts hl _
      cases ts with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons row ms ih =>
      intro ts hl ha
      cases ts with
      | nil => simp at hl
      | cons t ts =>
        have hhead := ha (row, t) (by simp)
        dsimp only at hhead
        simp only [evalFlat, List.map_cons, List.cons.injEq]
        refine ⟨?_, ih ts (by simpa using hl) (fun p hp => ha p (by simp [hp]))⟩
        rw [← hhead.2, evalVec7_linComb, evalVec7_linComb, heq]
  exact hgo M target hlen hall

/-! ## The 5-Step Q7D Conditional-Copy Tower -/

section Tower

variable {G : Type u} {Ω₀ : Type v} [AddCommGroup G] [Fintype Ω₀] (μ₀ : FinProb Ω₀) (X Y : Ω₀ → G)

-- Step 1: copy Y given X -> (a, b, c)
abbrev Ω₁ (Ω₀ : Type*) := Ω₀ × Ω₀
noncomputable def μ₁ : FinProb (Ω₁ Ω₀) := FinProb.condCopy μ₀ X
def a₁ (q : Ω₁ Ω₀) : G := X q.1
def b₁ (q : Ω₁ Ω₀) : G := Y q.1
def c₁ (q : Ω₁ Ω₀) : G := Y q.2

-- Step 2: copy a given (b, c) -> (a, b, c, d)
abbrev Ω₂ (Ω₀ : Type*) := Ω₁ Ω₀ × Ω₁ Ω₀
noncomputable def μ₂ : FinProb (Ω₂ Ω₀) := FinProb.condCopy (μ₁ μ₀ X) (fun q => (b₁ Y q, c₁ Y q))
def a₂ (q : Ω₂ Ω₀) : G := a₁ X q.1
def b₂ (q : Ω₂ Ω₀) : G := b₁ Y q.1
def c₂ (q : Ω₂ Ω₀) : G := c₁ Y q.1
def d₂ (q : Ω₂ Ω₀) : G := a₁ X q.2

-- Step 3: copy (a, b) given (a + b, c, d) -> (a, b, c, d, t)
abbrev Ω₃ (Ω₀ : Type*) := Ω₂ Ω₀ × Ω₂ Ω₀
noncomputable def μ₃ : FinProb (Ω₃ Ω₀) :=
  FinProb.condCopy (μ₂ μ₀ X Y) (fun q => (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q))
def a₃ (q : Ω₃ Ω₀) : G := a₂ X q.1
def b₃ (q : Ω₃ Ω₀) : G := b₂ Y q.1
def c₃ (q : Ω₃ Ω₀) : G := c₂ Y q.1
def d₃ (q : Ω₃ Ω₀) : G := d₂ X q.1
def t₃ (q : Ω₃ Ω₀) : G := a₂ X q.2 - a₂ X q.1

-- Step 4: copy (c, d) given (c + d, a, b) -> (a, b, c, d, t, w)
abbrev Ω₄ (Ω₀ : Type*) := Ω₃ Ω₀ × Ω₃ Ω₀
noncomputable def μ₄ : FinProb (Ω₄ Ω₀) :=
  FinProb.condCopy (μ₃ μ₀ X Y) (fun q => (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))
def a₄ (q : Ω₄ Ω₀) : G := a₃ X q.1
def b₄ (q : Ω₄ Ω₀) : G := b₃ Y q.1
def c₄ (q : Ω₄ Ω₀) : G := c₃ Y q.1
def d₄ (q : Ω₄ Ω₀) : G := d₃ X q.1
def t₄ (q : Ω₄ Ω₀) : G := t₃ X q.1
def w₄ (q : Ω₄ Ω₀) : G := d₃ X q.2 - d₃ X q.1

-- Step 5: copy (c, d) given (c + d, a + t, b - t) -> (a, b, c, d, t, w, z)
abbrev Ω₅ (Ω₀ : Type*) := Ω₄ Ω₀ × Ω₄ Ω₀
noncomputable def μ₅ : FinProb (Ω₅ Ω₀) :=
  FinProb.condCopy (μ₄ μ₀ X Y) (fun q => (c₄ Y q + d₄ X q, a₄ X q + t₄ X q, b₄ Y q - t₄ X q))
def a₅ (q : Ω₅ Ω₀) : G := a₄ X q.1
def b₅ (q : Ω₅ Ω₀) : G := b₄ Y q.1
def c₅ (q : Ω₅ Ω₀) : G := c₄ Y q.1
def d₅ (q : Ω₅ Ω₀) : G := d₄ X q.1
def t₅ (q : Ω₅ Ω₀) : G := t₄ X q.1
def w₅ (q : Ω₅ Ω₀) : G := w₄ X q.1
def z₅ (q : Ω₅ Ω₀) : G := d₄ X q.2 - d₄ X q.1

def tuple5 (q : Ω₅ Ω₀) : Tuple7 G :=
  (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q, t₅ X q, w₅ X q, z₅ X q)

/-! ### Exact Closed-Form Masses & Marginal Laws at Every Step -/

/-- Helper: re-index `mass` through a bijection (involution) on values! -/
lemma mass_comp_equiv {Ω α β : Type*} [Fintype Ω] (μ : FinProb Ω) (F : Ω → α)
    (e : α ≃ β) (b : β) :
    FinProb.mass μ (e ∘ F) b = FinProb.mass μ F (e.symm b) := by
  unfold FinProb.mass
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω; simp [Function.comp_apply, Equiv.eq_symm_apply]

lemma mass_eq_of_supp_eq {Ω α : Type*} [Fintype Ω] (μ : FinProb Ω) (F F' : Ω → α)
    (h : ∀ ω, 0 < μ.p ω → F ω = F' ω) (a : α) :
    FinProb.mass μ F a = FinProb.mass μ F' a := by
  rw [FinProb.mass_eq_sum_ite, FinProb.mass_eq_sum_ite]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : μ.p ω = 0
  · simp [hp]
  · have hpos : 0 < μ.p ω := lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hp)
    rw [h ω hpos]

lemma mass_pos_of_joint_pos {Ω α β : Type*} [Fintype Ω] (μ : FinProb Ω)
    (F : Ω → α) (G : Ω → β) (a : α) (b : β)
    (h : 0 < FinProb.mass μ (fun ω => (F ω, G ω)) (a, b)) :
    0 < FinProb.mass μ G b := by
  rcases (FinProb.mass_pos_iff _ _ _).mp h with ⟨ω, heq, hp⟩
  exact (FinProb.mass_pos_iff _ _ _).mpr ⟨ω, (Prod.mk.inj heq).2, hp⟩

lemma mass_map_pos_of_pos {Ω α β : Type*} [Fintype Ω] (μ : FinProb Ω)
    (F : Ω → α) (f : α → β) (a : α)
    (h : 0 < FinProb.mass μ F a) :
    0 < FinProb.mass μ (f ∘ F) (f a) := by
  rcases (FinProb.mass_pos_iff _ _ _).mp h with ⟨ω, heq, hp⟩
  exact (FinProb.mass_pos_iff _ _ _).mpr ⟨ω, congrArg f heq, hp⟩

-- Step 1 mass & b↔c symmetry:
omit [AddCommGroup G] in
lemma μ₁_mass_abc (a b c : G) :
    FinProb.mass (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q, c₁ Y q)) (a, b, c) =
      if 0 < FinProb.mass μ₀ X a then
        FinProb.mass μ₀ (fun ω => (X ω, Y ω)) (a, b) *
        FinProb.mass μ₀ (fun ω => (X ω, Y ω)) (a, c) / FinProb.mass μ₀ X a
      else 0 := by
  let e : (G × G) × G ≃ G × G × G :=
    { toFun := fun t => (t.2, t.1.1, t.1.2)
      invFun := fun t => ((t.2.1, t.2.2), t.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h1 := mass_comp_equiv (μ₁ μ₀ X) (fun q => ((Y q.1, Y q.2), X q.1)) e (a, b, c)
  change FinProb.mass (μ₁ μ₀ X) (e ∘ fun q => ((Y q.1, Y q.2), X q.1)) (a, b, c) = _
  rw [h1]
  simp only [e, Equiv.coe_fn_symm_mk]
  rw [μ₁, FinProb.condCopy_mass_factor]
  have hswap : ∀ y : G, FinProb.mass μ₀ (fun ω => (Y ω, X ω)) (y, a) =
      FinProb.mass μ₀ (fun ω => (X ω, Y ω)) (a, y) := fun y => by
    have := mass_comp_equiv μ₀ (fun ω => (X ω, Y ω)) (Equiv.prodComm G G) (y, a)
    simpa [Function.comp_def] using this
  rw [hswap b, hswap c]

omit [AddCommGroup G] in
lemma μ₁_swap_bc :
    FinProb.SameLaw (μ₁ μ₀ X) (fun q => (a₁ X q, c₁ Y q, b₁ Y q))
                    (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q, c₁ Y q)) := by
  intro ⟨a, b, c⟩
  let e : G × G × G ≃ G × G × G :=
    { toFun := fun t => (t.1, t.2.2, t.2.1)
      invFun := fun t => (t.1, t.2.2, t.2.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h1 := mass_comp_equiv (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q, c₁ Y q)) e (a, b, c)
  change FinProb.mass (μ₁ μ₀ X) (e ∘ fun q => (a₁ X q, b₁ Y q, c₁ Y q)) (a, b, c) = _
  rw [h1]; simp only [e, Equiv.coe_fn_symm_mk]; rw [μ₁_mass_abc, μ₁_mass_abc]
  split_ifs <;> ring

omit [AddCommGroup G] in
lemma μ₁_ab_sameLaw :
    FinProb.SameLaw (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q)) μ₀ (fun ω => (X ω, Y ω)) :=
  FinProb.sameLaw_comp (FinProb.condCopy_fst_sameLaw μ₀ X) (fun ω => (X ω, Y ω))

omit [AddCommGroup G] in
lemma μ₁_ac_sameLaw :
    FinProb.SameLaw (μ₁ μ₀ X) (fun q => (a₁ X q, c₁ Y q)) μ₀ (fun ω => (X ω, Y ω)) := by
  have h1 : FinProb.SameLaw (μ₁ μ₀ X) (fun q => (a₁ X q, c₁ Y q)) (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q)) :=
    FinProb.sameLaw_comp (μ₁_swap_bc μ₀ X Y) (fun t => (t.1, t.2.1))
  intro p; exact (h1 p).trans (μ₁_ab_sameLaw μ₀ X Y p)

-- Step 2 mass & S3 (a↔d), S4 (b↔c) symmetries:
omit [AddCommGroup G] in
lemma μ₂_mass_abcd (a b c d : G) :
    FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a, b, c, d) =
      if 0 < FinProb.mass (μ₁ μ₀ X) (fun q => (b₁ Y q, c₁ Y q)) (b, c) then
        FinProb.mass (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q, c₁ Y q)) (a, b, c) *
        FinProb.mass (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q, c₁ Y q)) (d, b, c) /
        FinProb.mass (μ₁ μ₀ X) (fun q => (b₁ Y q, c₁ Y q)) (b, c)
      else 0 := by
  let e : (G × G) × (G × G) ≃ G × G × G × G :=
    { toFun := fun t => (t.1.1, t.2.1, t.2.2, t.1.2)
      invFun := fun t => ((t.1, t.2.2.2), (t.2.1, t.2.2.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have h1 := mass_comp_equiv (μ₂ μ₀ X Y) (fun q => ((a₁ X q.1, a₁ X q.2), (b₁ Y q.1, c₁ Y q.1))) e (a, b, c, d)
  change FinProb.mass (μ₂ μ₀ X Y) (e ∘ fun q => ((a₁ X q.1, a₁ X q.2), (b₁ Y q.1, c₁ Y q.1))) (a, b, c, d) = _
  rw [h1]; simp only [e, Equiv.coe_fn_symm_mk]; rw [μ₂, FinProb.condCopy_mass_factor]

omit [AddCommGroup G] in
lemma μ₂_sym_ad :
    FinProb.SameLaw (μ₂ μ₀ X Y) (fun q => (d₂ X q, b₂ Y q, c₂ Y q, a₂ X q))
                    (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) := by
  intro ⟨a, b, c, d⟩
  let e : G × G × G × G ≃ G × G × G × G :=
    { toFun := fun t => (t.2.2.2, t.2.1, t.2.2.1, t.1)
      invFun := fun t => (t.2.2.2, t.2.1, t.2.2.1, t.1)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have h1 := mass_comp_equiv (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) e (a, b, c, d)
  change FinProb.mass (μ₂ μ₀ X Y) (e ∘ fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a, b, c, d) = _
  rw [h1]; simp only [e, Equiv.coe_fn_symm_mk]; rw [μ₂_mass_abcd, μ₂_mass_abcd]
  split_ifs <;> ring

omit [AddCommGroup G] in
lemma μ₂_sym_bc :
    FinProb.SameLaw (μ₂ μ₀ X Y) (fun q => (a₂ X q, c₂ Y q, b₂ Y q, d₂ X q))
                    (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) := by
  intro ⟨a, b, c, d⟩
  let e : G × G × G × G ≃ G × G × G × G :=
    { toFun := fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)
      invFun := fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have h1 := mass_comp_equiv (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) e (a, b, c, d)
  change FinProb.mass (μ₂ μ₀ X Y) (e ∘ fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a, b, c, d) = _
  rw [h1]; simp only [e, Equiv.coe_fn_symm_mk]; rw [μ₂_mass_abcd, μ₂_mass_abcd]
  have hbc : FinProb.mass (μ₁ μ₀ X) (fun q => (b₁ Y q, c₁ Y q)) (c, b) =
             FinProb.mass (μ₁ μ₀ X) (fun q => (b₁ Y q, c₁ Y q)) (b, c) := by
    have hsw := FinProb.sameLaw_comp (μ₁_swap_bc μ₀ X Y) (fun t => (t.2.1, t.2.2)) (b, c)
    have h2 := mass_comp_equiv (μ₁ μ₀ X) (fun q => (b₁ Y q, c₁ Y q)) (Equiv.prodComm G G) (b, c)
    simpa [Function.comp_def] using h2.symm.trans hsw
  have habc : ∀ x : G, FinProb.mass (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q, c₁ Y q)) (x, c, b) =
      FinProb.mass (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q, c₁ Y q)) (x, b, c) := fun x => by
    rw [μ₁_mass_abc, μ₁_mass_abc]; split_ifs <;> ring
  rw [hbc, habc a, habc d]

omit [AddCommGroup G] in
lemma μ₂_sym_dcba :
    FinProb.SameLaw (μ₂ μ₀ X Y) (fun q => (d₂ X q, c₂ Y q, b₂ Y q, a₂ X q))
                    (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) := by
  intro t
  have h1 := FinProb.sameLaw_comp (μ₂_sym_ad μ₀ X Y) (fun u => (u.1, u.2.2.1, u.2.1, u.2.2.2)) t
  have h2 := μ₂_sym_bc μ₀ X Y t
  exact h1.trans h2

omit [AddCommGroup G] in
lemma μ₂_abc_sameLaw :
    FinProb.SameLaw (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q))
                    (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q, c₁ Y q)) :=
  FinProb.sameLaw_comp (FinProb.condCopy_fst_sameLaw _ _) (fun q => (a₁ X q, b₁ Y q, c₁ Y q))

-- Step 3 mass & swap (a,b,c,d,t) ↔ (a+t,b-t,c,d,-t):
lemma μ₃_mass_abcdt (a b c d t : G) :
    FinProb.mass (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) (a, b, c, d, t) =
      if 0 < FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q)) (a + b, c, d) then
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a, b, c, d) *
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a + t, b - t, c, d) /
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q)) (a + b, c, d)
      else 0 := by
  let e : (G × G) × (G × G × G) ≃ G × G × G × G × G :=
    { toFun := fun u => (u.1.1, u.2.1 - u.1.1, u.2.2.1, u.2.2.2, u.1.2 - u.1.1)
      invFun := fun u => ((u.1, u.1 + u.2.2.2.2), (u.1 + u.2.1, u.2.2.1, u.2.2.2.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => by ext <;> dsimp <;> abel
      right_inv := fun ⟨_, _, _, _, _⟩ => by ext <;> dsimp <;> abel }
  have hfn : (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) =
      e ∘ (fun q => ((a₂ X q.1, a₂ X q.2), (a₂ X q.1 + b₂ Y q.1, c₂ Y q.1, d₂ X q.1))) := by
    funext q; simp [e, a₃, b₃, c₃, d₃, t₃, add_sub_cancel_left]
  rw [hfn, mass_comp_equiv]; simp only [e, Equiv.coe_fn_symm_mk]; rw [μ₃, FinProb.condCopy_mass_factor]
  let e2 : G × (G × G × G) ≃ G × G × G × G :=
    { toFun := fun u => (u.1, u.2.1 - u.1, u.2.2.1, u.2.2.2)
      invFun := fun u => (u.1, (u.1 + u.2.1, u.2.2.1, u.2.2.2))
      left_inv := fun ⟨_, ⟨_, _, _⟩⟩ => by (ext <;> dsimp); abel
      right_inv := fun ⟨_, _, _, _⟩ => by (ext <;> dsimp); abel }
  have hm2 : ∀ x : G, FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q))) (x, (a + b, c, d)) =
      FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (x, a + b - x, c, d) := fun x => by
    have h2 := mass_comp_equiv (μ₂ μ₀ X Y) (fun q => (a₂ X q, (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q))) e2 (x, a + b - x, c, d)
    have hfn2 : e2 ∘ (fun q => (a₂ X q, (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q))) =
        (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) := by funext q; simp [e2]
    have hsym : e2.symm (x, a + b - x, c, d) = (x, (a + b, c, d)) := by (ext <;> dsimp [e2]); abel
    rw [hfn2, hsym] at h2; exact h2.symm
  rw [hm2 a, hm2 (a + t)]
  have ha1 : a + b - a = b := by abel
  have ha2 : a + b - (a + t) = b - t := by abel
  rw [ha1, ha2]

lemma μ₃_sym_t :
    FinProb.SameLaw (μ₃ μ₀ X Y) (fun q => (a₃ X q + t₃ X q, b₃ Y q - t₃ X q, c₃ Y q, d₃ X q, -t₃ X q))
                    (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) := by
  intro ⟨a, b, c, d, t⟩
  let e : G × G × G × G × G ≃ G × G × G × G × G :=
    { toFun := fun u => (u.1 + u.2.2.2.2, u.2.1 - u.2.2.2.2, u.2.2.1, u.2.2.2.1, -u.2.2.2.2)
      invFun := fun u => (u.1 + u.2.2.2.2, u.2.1 - u.2.2.2.2, u.2.2.1, u.2.2.2.1, -u.2.2.2.2)
      left_inv := fun ⟨_, _, _, _, _⟩ => by ext <;> dsimp <;> abel
      right_inv := fun ⟨_, _, _, _, _⟩ => by ext <;> dsimp <;> abel }
  have h1 := mass_comp_equiv (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) e (a, b, c, d, t)
  change FinProb.mass (μ₃ μ₀ X Y) (e ∘ fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) (a, b, c, d, t) = _
  rw [h1]; simp only [e, Equiv.coe_fn_symm_mk]; rw [μ₃_mass_abcdt, μ₃_mass_abcdt]
  have hs1 : (a + t) + (b - t) = a + b := by abel
  have hs2 : (a + t) + (-t) = a := by abel
  have hs3 : (b - t) - (-t) = b := by abel
  rw [hs1, hs2, hs3]
  split_ifs <;> ring

lemma μ₃_abcd_sameLaw :
    FinProb.SameLaw (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q))
                    (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) :=
  FinProb.sameLaw_comp (FinProb.condCopy_fst_sameLaw _ _) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q))

-- Step 4 mass & S1 ((a,b,c,d,t,w) ↔ (d,c,b,a,w,t)), S2 ((a,b,c,d,w) ↔ (a,b,c-w,d+w,-w)):
lemma μ₄_mass_abcdtw (a b c d t w : G) :
    FinProb.mass (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q)) (a, b, c, d, t, w) =
      if 0 < FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (c + d, a, b) then
        FinProb.mass (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) (a, b, c, d, t) *
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a, b, c - w, d + w) /
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (c + d, a, b)
      else 0 := by
  let e : ((G × G) × G) × (G × G × G) ≃ G × G × G × G × G × G :=
    { toFun := fun u => (u.2.2.1, u.2.2.2, u.2.1 - u.1.1.1, u.1.1.1, u.1.1.2, u.1.2 - u.1.1.1)
      invFun := fun u => (((u.2.2.2.1, u.2.2.2.2.1), u.2.2.2.1 + u.2.2.2.2.2), (u.2.2.1 + u.2.2.2.1, u.1, u.2.1))
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _, _⟩⟩ => by ext <;> dsimp <;> abel
      right_inv := fun ⟨_, _, _, _, _, _⟩ => by ext <;> dsimp <;> abel }
  have hfn : (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q)) =
      e ∘ (fun q => (((d₃ X q.1, t₃ X q.1), d₃ X q.2), (c₃ Y q.1 + d₃ X q.1, a₃ X q.1, b₃ Y q.1))) := by
    funext q; simp [e, a₄, b₄, c₄, d₄, t₄, w₄, add_sub_cancel_right]
  rw [hfn, mass_comp_equiv]; simp only [e, Equiv.coe_fn_symm_mk]
  rw [μ₄, FinProb.condCopy_mass_factor (μ₃ μ₀ X Y) (fun q => (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))
        (fun q => (d₃ X q, t₃ X q)) (d₃ X) (d, t) (d + w) (c + d, a, b)]
  have hZ : FinProb.mass (μ₃ μ₀ X Y) (fun q => (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q)) (c + d, a, b) =
      FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (c + d, a, b) :=
    FinProb.sameLaw_comp (μ₃_abcd_sameLaw μ₀ X Y) (fun u => (u.2.2.1 + u.2.2.2, u.1, u.2.1)) (c + d, a, b)
  let eF : (G × G) × (G × G × G) ≃ G × G × G × G × G :=
    { toFun := fun u => (u.2.2.1, u.2.2.2, u.2.1 - u.1.1, u.1.1, u.1.2)
      invFun := fun u => ((u.2.2.2.1, u.2.2.2.2), (u.2.2.1 + u.2.2.2.1, u.1, u.2.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => by (ext <;> dsimp); abel
      right_inv := fun ⟨_, _, _, _, _⟩ => by (ext <;> dsimp); abel }
  have hF : FinProb.mass (μ₃ μ₀ X Y) (fun q => ((d₃ X q, t₃ X q), (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q)))
      ((d, t), (c + d, a, b)) =
      FinProb.mass (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) (a, b, c, d, t) := by
    have h := mass_comp_equiv (μ₃ μ₀ X Y) (fun q => ((d₃ X q, t₃ X q), (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))) eF (a, b, c, d, t)
    have hfnF : eF ∘ (fun q => ((d₃ X q, t₃ X q), (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))) =
        (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) := by funext q; simp [eF]
    rw [hfnF] at h; exact h.symm
  let eG : G × (G × G × G) ≃ G × G × G × G :=
    { toFun := fun u => (u.2.2.1, u.2.2.2, u.2.1 - u.1, u.1)
      invFun := fun u => (u.2.2.2, (u.2.2.1 + u.2.2.2, u.1, u.2.1))
      left_inv := fun ⟨_, ⟨_, _, _⟩⟩ => by (ext <;> dsimp); abel
      right_inv := fun ⟨_, _, _, _⟩ => by (ext <;> dsimp); abel }
  have hG : FinProb.mass (μ₃ μ₀ X Y) (fun q => (d₃ X q, (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))) (d + w, (c + d, a, b)) =
      FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a, b, c - w, d + w) := by
    have h := mass_comp_equiv (μ₃ μ₀ X Y) (fun q => (d₃ X q, (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))) eG (a, b, c - w, d + w)
    have hfnG : eG ∘ (fun q => (d₃ X q, (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))) =
        (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q)) := by funext q; simp [eG]
    have hsymG : eG.symm (a, b, c - w, d + w) = (d + w, (c + d, a, b)) := by (ext <;> dsimp [eG]); abel
    rw [hfnG, hsymG] at h
    exact h.symm.trans (μ₃_abcd_sameLaw μ₀ X Y (a, b, c - w, d + w))
  rw [hZ, hF, hG]

lemma μ₄_sym1 :
    FinProb.SameLaw (μ₄ μ₀ X Y) (fun q => (d₄ X q, c₄ Y q, b₄ Y q, a₄ X q, w₄ X q, t₄ X q))
                    (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q)) := by
  intro ⟨a, b, c, d, t, w⟩
  let e : G × G × G × G × G × G ≃ G × G × G × G × G × G :=
    { toFun := fun u => (u.2.2.2.1, u.2.2.1, u.2.1, u.1, u.2.2.2.2.2, u.2.2.2.2.1)
      invFun := fun u => (u.2.2.2.1, u.2.2.1, u.2.1, u.1, u.2.2.2.2.2, u.2.2.2.2.1)
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }
  have h1 := mass_comp_equiv (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q)) e (a, b, c, d, t, w)
  change FinProb.mass (μ₄ μ₀ X Y) (e ∘ fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q)) (a, b, c, d, t, w) = _
  rw [h1]; simp only [e, Equiv.coe_fn_symm_mk]; rw [μ₄_mass_abcdtw, μ₄_mass_abcdtw, μ₃_mass_abcdt, μ₃_mass_abcdt]
  have hP2 : ∀ x y u v : G,
      FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (v, u, y, x) =
      FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (x, y, u, v) := fun x y u v => by
    let ed : G × G × G × G ≃ G × G × G × G :=
      { toFun := fun r => (r.2.2.2, r.2.2.1, r.2.1, r.1)
        invFun := fun r => (r.2.2.2, r.2.2.1, r.2.1, r.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have h := mass_comp_equiv (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) ed (x, y, u, v)
    exact h.symm.trans (μ₂_sym_dcba μ₀ X Y (x, y, u, v))
  have hD1 : FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (b + a, d, c) =
             FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q)) (a + b, c, d) := by
    have h4 := FinProb.sameLaw_comp (μ₂_sym_dcba μ₀ X Y) (fun r => (r.2.2.1 + r.2.2.2, r.2.1, r.1)) (a + b, c, d)
    have h5 : (fun r : G × G × G × G => (r.2.2.1 + r.2.2.2, r.2.1, r.1)) ∘
        (fun q => (d₂ X q, c₂ Y q, b₂ Y q, a₂ X q)) =
        (fun q => (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q)) := by funext q; simp [add_comm]
    rw [h5] at h4
    have h6 : FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (b + a, d, c) =
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, b₂ Y q, a₂ X q)) (a + b, c, d) := by
      let es : G × G × G ≃ G × G × G :=
        { toFun := fun r => (r.1, r.2.2, r.2.1)
          invFun := fun r => (r.1, r.2.2, r.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have := mass_comp_equiv (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) es (a + b, c, d)
      simpa [es, Function.comp_def, add_comm] using this.symm
    exact h6.trans h4.symm
  have hD2 : FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q)) (d + c, b, a) =
             FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (c + d, a, b) := by
    have h4 := FinProb.sameLaw_comp (μ₂_sym_dcba μ₀ X Y) (fun r => (r.1 + r.2.1, r.2.2.2, r.2.2.1)) (c + d, a, b)
    have h5 : (fun r : G × G × G × G => (r.1 + r.2.1, r.2.2.2, r.2.2.1)) ∘
        (fun q => (d₂ X q, c₂ Y q, b₂ Y q, a₂ X q)) =
        (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) := by funext q; simp [add_comm]
    rw [h5] at h4
    have h6 : FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q)) (d + c, b, a) =
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q + b₂ Y q, d₂ X q, c₂ Y q)) (c + d, a, b) := by
      let es : G × G × G ≃ G × G × G :=
        { toFun := fun r => (r.1, r.2.2, r.2.1)
          invFun := fun r => (r.1, r.2.2, r.2.1)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have := mass_comp_equiv (μ₂ μ₀ X Y) (fun q => (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q)) es (c + d, a, b)
      simpa [es, Function.comp_def, add_comm] using this.symm
    exact h6.trans h4.symm
  rw [hD1, hD2, hP2 a b c d, hP2 a b (c - w) (d + w), hP2 (a + t) (b - t) c d]
  split_ifs with h1 h2 h2
  · ring
  · simp
  · simp
  · rfl

lemma μ₄_mass_abcdw (a b c d w : G) :
    FinProb.mass (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, w₄ X q)) (a, b, c, d, w) =
      if 0 < FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (c + d, a, b) then
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a, b, c, d) *
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a, b, c - w, d + w) /
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (c + d, a, b)
      else 0 := by
  let e : (G × G) × (G × G × G) ≃ G × G × G × G × G :=
    { toFun := fun u => (u.2.2.1, u.2.2.2, u.2.1 - u.1.1, u.1.1, u.1.2 - u.1.1)
      invFun := fun u => ((u.2.2.2.1, u.2.2.2.1 + u.2.2.2.2), (u.2.2.1 + u.2.2.2.1, u.1, u.2.1))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => by ext <;> dsimp <;> abel
      right_inv := fun ⟨_, _, _, _, _⟩ => by ext <;> dsimp <;> abel }
  have hfn : (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, w₄ X q)) =
      e ∘ (fun q => ((d₃ X q.1, d₃ X q.2), (c₃ Y q.1 + d₃ X q.1, a₃ X q.1, b₃ Y q.1))) := by
    funext q; simp [e, a₄, b₄, c₄, d₄, w₄, add_sub_cancel_right]
  rw [hfn, mass_comp_equiv]; simp only [e, Equiv.coe_fn_symm_mk]
  rw [μ₄, FinProb.condCopy_mass_factor (μ₃ μ₀ X Y) (fun q => (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))
        (d₃ X) (d₃ X) d (d + w) (c + d, a, b)]
  have hZ : FinProb.mass (μ₃ μ₀ X Y) (fun q => (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q)) (c + d, a, b) =
      FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (c + d, a, b) :=
    FinProb.sameLaw_comp (μ₃_abcd_sameLaw μ₀ X Y) (fun u => (u.2.2.1 + u.2.2.2, u.1, u.2.1)) (c + d, a, b)
  let eG : G × (G × G × G) ≃ G × G × G × G :=
    { toFun := fun u => (u.2.2.1, u.2.2.2, u.2.1 - u.1, u.1)
      invFun := fun u => (u.2.2.2, (u.2.2.1 + u.2.2.2, u.1, u.2.1))
      left_inv := fun ⟨_, ⟨_, _, _⟩⟩ => by (ext <;> dsimp); abel
      right_inv := fun ⟨_, _, _, _⟩ => by (ext <;> dsimp); abel }
  have hG : ∀ y : G, FinProb.mass (μ₃ μ₀ X Y) (fun q => (d₃ X q, (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))) (y, (c + d, a, b)) =
      FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a, b, c + d - y, y) := fun y => by
    have h := mass_comp_equiv (μ₃ μ₀ X Y) (fun q => (d₃ X q, (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))) eG (a, b, c + d - y, y)
    have hfnG : eG ∘ (fun q => (d₃ X q, (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q))) =
        (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q)) := by funext q; simp [eG]
    have hsymG : eG.symm (a, b, c + d - y, y) = (y, (c + d, a, b)) := by (ext <;> dsimp [eG]); abel
    rw [hfnG, hsymG] at h
    exact h.symm.trans (μ₃_abcd_sameLaw μ₀ X Y (a, b, c + d - y, y))
  rw [hZ, hG d, hG (d + w)]
  have hc1 : c + d - d = c := by abel
  have hc2 : c + d - (d + w) = c - w := by abel
  rw [hc1, hc2]

lemma μ₄_sym2 :
    FinProb.SameLaw (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q - w₄ X q, d₄ X q + w₄ X q, -w₄ X q))
                    (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, w₄ X q)) := by
  intro ⟨a, b, c, d, w⟩
  let e : G × G × G × G × G ≃ G × G × G × G × G :=
    { toFun := fun u => (u.1, u.2.1, u.2.2.1 - u.2.2.2.2, u.2.2.2.1 + u.2.2.2.2, -u.2.2.2.2)
      invFun := fun u => (u.1, u.2.1, u.2.2.1 - u.2.2.2.2, u.2.2.2.1 + u.2.2.2.2, -u.2.2.2.2)
      left_inv := fun ⟨_, _, _, _, _⟩ => by ext <;> dsimp <;> abel
      right_inv := fun ⟨_, _, _, _, _⟩ => by ext <;> dsimp <;> abel }
  have h1 := mass_comp_equiv (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, w₄ X q)) e (a, b, c, d, w)
  change FinProb.mass (μ₄ μ₀ X Y) (e ∘ fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, w₄ X q)) (a, b, c, d, w) = _
  rw [h1]; simp only [e, Equiv.coe_fn_symm_mk]; rw [μ₄_mass_abcdw, μ₄_mass_abcdw]
  have hs1 : (c - w) + (d + w) = c + d := by abel
  have hs2 : (c - w) - (-w) = c := by abel
  have hs3 : (d + w) + (-w) = d := by abel
  rw [hs1, hs2, hs3]
  split_ifs <;> ring

lemma μ₄_abcdt_sameLaw :
    FinProb.SameLaw (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q))
                    (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) :=
  FinProb.sameLaw_comp (FinProb.condCopy_fst_sameLaw _ _) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q))

-- Step 5 mass & S0 ((a,b,c,d,t,w,z) ↔ (a+t,b-t,c,d,-t,z,w)):
lemma μ₅_mass_abcdtwz (a b c d t w z : G) :
    FinProb.mass (μ₅ μ₀ X Y) (tuple5 X Y) (a, b, c, d, t, w, z) =
      if 0 < FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (c + d, a + t, b - t) then
        FinProb.mass (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q)) (a, b, c, d, t, w) *
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a + t, b - t, c - z, d + z) /
        FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (c + d, a + t, b - t)
      else 0 := by
  let e : ((G × G × G) × G) × (G × G × G) ≃ Tuple7 G :=
    { toFun := fun u => (u.2.2.1 - u.1.1.2.1, u.2.2.2 + u.1.1.2.1, u.2.1 - u.1.1.1, u.1.1.1, u.1.1.2.1, u.1.1.2.2, u.1.2 - u.1.1.1)
      invFun := fun u => (((u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1), u.2.2.2.1 + u.2.2.2.2.2.2),
                          (u.2.2.1 + u.2.2.2.1, u.1 + u.2.2.2.2.1, u.2.1 - u.2.2.2.2.1))
      left_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, ⟨_, _, _⟩⟩ => by ext <;> dsimp <;> abel
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => by ext <;> dsimp <;> abel }
  have hfn : tuple5 X Y =
      e ∘ (fun q => (((d₄ X q.1, t₄ X q.1, w₄ X q.1), d₄ X q.2),
                     (c₄ Y q.1 + d₄ X q.1, a₄ X q.1 + t₄ X q.1, b₄ Y q.1 - t₄ X q.1))) := by
    funext q; ext <;> dsimp [tuple5, e, a₅, b₅, c₅, d₅, t₅, w₅, z₅] <;> abel
  rw [hfn, mass_comp_equiv]; simp only [e, Equiv.coe_fn_symm_mk]
  rw [μ₅, FinProb.condCopy_mass_factor (μ₄ μ₀ X Y) (fun q => (c₄ Y q + d₄ X q, a₄ X q + t₄ X q, b₄ Y q - t₄ X q))
        (fun q => (d₄ X q, t₄ X q, w₄ X q)) (d₄ X) (d, t, w) (d + z) (c + d, a + t, b - t)]
  have hmarg : FinProb.SameLaw (μ₄ μ₀ X Y) (fun q => (a₄ X q + t₄ X q, b₄ Y q - t₄ X q, c₄ Y q, d₄ X q))
                               (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) := by
    intro p
    have h1 := FinProb.sameLaw_comp (μ₄_abcdt_sameLaw μ₀ X Y) (fun u => (u.1 + u.2.2.2.2, u.2.1 - u.2.2.2.2, u.2.2.1, u.2.2.2.1)) p
    have h2 := FinProb.sameLaw_comp (μ₃_sym_t μ₀ X Y) (fun u => (u.1, u.2.1, u.2.2.1, u.2.2.2.1)) p
    have h3 := μ₃_abcd_sameLaw μ₀ X Y p
    exact h1.trans (h2.trans h3)
  have hZ : FinProb.mass (μ₄ μ₀ X Y) (fun q => (c₄ Y q + d₄ X q, a₄ X q + t₄ X q, b₄ Y q - t₄ X q)) (c + d, a + t, b - t) =
      FinProb.mass (μ₂ μ₀ X Y) (fun q => (c₂ Y q + d₂ X q, a₂ X q, b₂ Y q)) (c + d, a + t, b - t) :=
    FinProb.sameLaw_comp hmarg (fun u => (u.2.2.1 + u.2.2.2, u.1, u.2.1)) (c + d, a + t, b - t)
  let eF : (G × G × G) × (G × G × G) ≃ G × G × G × G × G × G :=
    { toFun := fun u => (u.2.2.1 - u.1.2.1, u.2.2.2 + u.1.2.1, u.2.1 - u.1.1, u.1.1, u.1.2.1, u.1.2.2)
      invFun := fun u => ((u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2), (u.2.2.1 + u.2.2.2.1, u.1 + u.2.2.2.2.1, u.2.1 - u.2.2.2.2.1))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => by ext <;> dsimp <;> abel
      right_inv := fun ⟨_, _, _, _, _, _⟩ => by ext <;> dsimp <;> abel }
  have hF : FinProb.mass (μ₄ μ₀ X Y) (fun q => ((d₄ X q, t₄ X q, w₄ X q), (c₄ Y q + d₄ X q, a₄ X q + t₄ X q, b₄ Y q - t₄ X q)))
      ((d, t, w), (c + d, a + t, b - t)) =
      FinProb.mass (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q)) (a, b, c, d, t, w) := by
    have h := mass_comp_equiv (μ₄ μ₀ X Y)
      (fun q => ((d₄ X q, t₄ X q, w₄ X q), (c₄ Y q + d₄ X q, a₄ X q + t₄ X q, b₄ Y q - t₄ X q))) eF (a, b, c, d, t, w)
    have hfnF : eF ∘ (fun q => ((d₄ X q, t₄ X q, w₄ X q), (c₄ Y q + d₄ X q, a₄ X q + t₄ X q, b₄ Y q - t₄ X q))) =
        (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q)) := by
      funext q; ext <;> dsimp [eF] <;> abel
    rw [hfnF] at h; exact h.symm
  let eG : G × (G × G × G) ≃ G × G × G × G :=
    { toFun := fun u => (u.2.2.1, u.2.2.2, u.2.1 - u.1, u.1)
      invFun := fun u => (u.2.2.2, (u.2.2.1 + u.2.2.2, u.1, u.2.1))
      left_inv := fun ⟨_, ⟨_, _, _⟩⟩ => by (ext <;> dsimp); abel
      right_inv := fun ⟨_, _, _, _⟩ => by (ext <;> dsimp); abel }
  have hG : FinProb.mass (μ₄ μ₀ X Y) (fun q => (d₄ X q, (c₄ Y q + d₄ X q, a₄ X q + t₄ X q, b₄ Y q - t₄ X q)))
      (d + z, (c + d, a + t, b - t)) =
      FinProb.mass (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) (a + t, b - t, c - z, d + z) := by
    have h := mass_comp_equiv (μ₄ μ₀ X Y)
      (fun q => (d₄ X q, (c₄ Y q + d₄ X q, a₄ X q + t₄ X q, b₄ Y q - t₄ X q))) eG (a + t, b - t, c - z, d + z)
    have hfnG : eG ∘ (fun q => (d₄ X q, (c₄ Y q + d₄ X q, a₄ X q + t₄ X q, b₄ Y q - t₄ X q))) =
        (fun q => (a₄ X q + t₄ X q, b₄ Y q - t₄ X q, c₄ Y q, d₄ X q)) := by
      funext q; (ext <;> dsimp [eG]); abel
    have hsymG : eG.symm (a + t, b - t, c - z, d + z) = (d + z, (c + d, a + t, b - t)) := by
      (ext <;> dsimp [eG]); abel
    rw [hfnG, hsymG] at h
    exact h.symm.trans (hmarg (a + t, b - t, c - z, d + z))
  rw [hZ, hF, hG]

lemma μ₅_sym0 :
    FinProb.SameLaw (μ₅ μ₀ X Y)
      (fun q => (a₅ X q + t₅ X q, b₅ Y q - t₅ X q, c₅ Y q, d₅ X q, -t₅ X q, z₅ X q, w₅ X q))
      (μ₅ μ₀ X Y) (tuple5 X Y) := by
  intro ⟨a, b, c, d, t, w, z⟩
  let e : Tuple7 G ≃ Tuple7 G :=
    { toFun := fun u => (u.1 + u.2.2.2.2.1, u.2.1 - u.2.2.2.2.1, u.2.2.1, u.2.2.2.1, -u.2.2.2.2.1, u.2.2.2.2.2.2, u.2.2.2.2.2.1)
      invFun := fun u => (u.1 + u.2.2.2.2.1, u.2.1 - u.2.2.2.2.1, u.2.2.1, u.2.2.2.1, -u.2.2.2.2.1, u.2.2.2.2.2.2, u.2.2.2.2.2.1)
      left_inv := fun ⟨_, _, _, _, _, _, _⟩ => by ext <;> dsimp <;> abel
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => by ext <;> dsimp <;> abel }
  have h1 := mass_comp_equiv (μ₅ μ₀ X Y) (tuple5 X Y) e (a, b, c, d, t, w, z)
  change FinProb.mass (μ₅ μ₀ X Y) (e ∘ tuple5 X Y) (a, b, c, d, t, w, z) = _
  rw [h1]; simp only [e, Equiv.coe_fn_symm_mk]; rw [μ₅_mass_abcdtwz, μ₅_mass_abcdtwz, μ₄_mass_abcdtw, μ₄_mass_abcdtw]
  have hs1 : a + t + -t = a := by abel
  have hs2 : b - t - -t = b := by abel
  rw [hs1, hs2]
  have hP3 : FinProb.mass (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) (a + t, b - t, c, d, -t) =
      FinProb.mass (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) (a, b, c, d, t) := by
    let e3 : G × G × G × G × G ≃ G × G × G × G × G :=
      { toFun := fun u => (u.1 + u.2.2.2.2, u.2.1 - u.2.2.2.2, u.2.2.1, u.2.2.2.1, -u.2.2.2.2)
        invFun := fun u => (u.1 + u.2.2.2.2, u.2.1 - u.2.2.2.2, u.2.2.1, u.2.2.2.1, -u.2.2.2.2)
        left_inv := fun ⟨_, _, _, _, _⟩ => by ext <;> dsimp <;> abel
        right_inv := fun ⟨_, _, _, _, _⟩ => by ext <;> dsimp <;> abel }
    have h := mass_comp_equiv (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) e3 (a, b, c, d, t)
    exact h.symm.trans (μ₃_sym_t μ₀ X Y (a, b, c, d, t))
  rw [hP3]
  split_ifs <;> ring

lemma μ₅_abcdtw_sameLaw :
    FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q, t₅ X q, w₅ X q))
                    (μ₄ μ₀ X Y) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q)) :=
  FinProb.sameLaw_comp (FinProb.condCopy_fst_sameLaw _ _) (fun q => (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q))

lemma μ₅_abcd_sameLaw :
    FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q))
                    (μ₂ μ₀ X Y) (fun q => (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) := by
  intro p
  have h1 := FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1, u.2.2.1, u.2.2.2.1)) p
  have h2 := FinProb.sameLaw_comp (μ₄_abcdt_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1, u.2.2.1, u.2.2.2.1)) p
  exact h1.trans (h2.trans (μ₃_abcd_sameLaw μ₀ X Y p))

/-! ### Entropy Invariance of All 5 Guarded Symmetries `applySym 0..4` -/

lemma evalVec7_applySym0 (r : Vec7) (g : Tuple7 G) :
    evalVec7 (applySym 0 r) g = evalVec7 r (g.1 + g.2.2.2.2.1, g.2.1 - g.2.2.2.2.1, g.2.2.1, g.2.2.2.1, -g.2.2.2.2.1, g.2.2.2.2.2.2, g.2.2.2.2.2.1) := by
  rcases g with ⟨a, b, c, d, t, w, z⟩
  simp only [evalVec7, applySym, sub_zsmul, smul_add, smul_sub, smul_neg]
  abel

lemma evalVec7_applySym1 (r : Vec7) (hg : symGuardVec 1 r = true) (g : Tuple7 G) :
    evalVec7 (applySym 1 r) g = evalVec7 r (g.2.2.2.1, g.2.2.1, g.2.1, g.1, g.2.2.2.2.2.1, g.2.2.2.2.1, 0) := by
  rcases g with ⟨a, b, c, d, t, w, z⟩
  have hv6 : r.v6 = 0 := eq_of_beq hg
  simp only [evalVec7, applySym, hv6, zero_zsmul, smul_zero, add_zero]
  abel

lemma evalVec7_applySym2 (r : Vec7) (hg : symGuardVec 2 r = true) (g : Tuple7 G) :
    evalVec7 (applySym 2 r) g = evalVec7 r (g.1, g.2.1, g.2.2.1 - g.2.2.2.2.2.1, g.2.2.2.1 + g.2.2.2.2.2.1, 0, -g.2.2.2.2.2.1, 0) := by
  rcases g with ⟨a, b, c, d, t, w, z⟩
  simp only [symGuardVec, Bool.and_eq_true, beq_iff_eq] at hg
  simp only [evalVec7, applySym, hg.1, hg.2, zero_zsmul, smul_zero, add_zero, sub_zsmul, smul_sub, smul_add, smul_neg]
  abel

lemma evalVec7_applySym3 (r : Vec7) (hg : symGuardVec 3 r = true) (g : Tuple7 G) :
    evalVec7 (applySym 3 r) g = evalVec7 r (g.2.2.2.1, g.2.1, g.2.2.1, g.1, 0, 0, 0) := by
  rcases g with ⟨a, b, c, d, t, w, z⟩
  simp only [symGuardVec, Bool.and_eq_true, beq_iff_eq] at hg
  simp only [evalVec7, applySym, hg.1.1, hg.1.2, hg.2, zero_zsmul, smul_zero, add_zero]
  abel

lemma evalVec7_applySym4 (r : Vec7) (hg : symGuardVec 4 r = true) (g : Tuple7 G) :
    evalVec7 (applySym 4 r) g = evalVec7 r (g.1, g.2.2.1, g.2.1, g.2.2.2.1, 0, 0, 0) := by
  rcases g with ⟨a, b, c, d, t, w, z⟩
  simp only [symGuardVec, Bool.and_eq_true, beq_iff_eq] at hg
  simp only [evalVec7, applySym, hg.1.1, hg.1.2, hg.2, zero_zsmul, smul_zero, add_zero]
  abel

lemma sym_preserves_H (idx : Nat) (f : List Vec7) (hg : symGuardFlat idx f = true) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (f.map (applySym idx)) (tuple5 X Y q)) =
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat f (tuple5 X Y q)) := by
  simp only [symGuardFlat, List.all_eq_true] at hg
  match idx with
  | 0 =>
    have hfn : (fun q => evalFlat (f.map (applySym 0)) (tuple5 X Y q)) =
        (fun u => evalFlat f u) ∘ (fun q => (a₅ X q + t₅ X q, b₅ Y q - t₅ X q, c₅ Y q, d₅ X q, -t₅ X q, z₅ X q, w₅ X q)) := by
      funext q; simp only [evalFlat, List.map_map, Function.comp_apply]
      refine List.map_congr_left fun r _ => evalVec7_applySym0 r (tuple5 X Y q)
    rw [hfn]
    exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp (μ₅_sym0 μ₀ X Y) (evalFlat f))
  | 1 =>
    let lift6 : (G × G × G × G × G × G) → Tuple7 G := fun u => (u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2, 0)
    have hL : (fun q => evalFlat (f.map (applySym 1)) (tuple5 X Y q)) =
        (fun u => evalFlat f (lift6 u)) ∘ (fun q => (d₅ X q, c₅ Y q, b₅ Y q, a₅ X q, w₅ X q, t₅ X q)) := by
      funext q; simp only [evalFlat, List.map_map, Function.comp_apply, lift6]
      refine List.map_congr_left fun r hr => evalVec7_applySym1 r (hg r hr) (tuple5 X Y q)
    have hR : (fun q => evalFlat f (tuple5 X Y q)) =
        (fun u => evalFlat f (lift6 u)) ∘ (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q, t₅ X q, w₅ X q)) := by
      funext q; simp only [evalFlat, Function.comp_apply, lift6]
      refine List.map_congr_left fun r hr => by
        have hv6 : r.v6 = 0 := eq_of_beq (hg r hr)
        simp [tuple5, evalVec7, hv6]
    rw [hL, hR]
    have hlaw : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (d₅ X q, c₅ Y q, b₅ Y q, a₅ X q, w₅ X q, t₅ X q))
                                (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q, t₅ X q, w₅ X q)) := by
      intro p
      have h1 := FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y) (fun u => (u.2.2.2.1, u.2.2.1, u.2.1, u.1, u.2.2.2.2.2, u.2.2.2.2.1)) p
      exact h1.trans ((μ₄_sym1 μ₀ X Y p).trans (μ₅_abcdtw_sameLaw μ₀ X Y p).symm)
    exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp hlaw (fun u => evalFlat f (lift6 u)))
  | 2 =>
    let lift5 : (G × G × G × G × G) → Tuple7 G := fun u => (u.1, u.2.1, u.2.2.1, u.2.2.2.1, 0, u.2.2.2.2, 0)
    have hL : (fun q => evalFlat (f.map (applySym 2)) (tuple5 X Y q)) =
        (fun u => evalFlat f (lift5 u)) ∘ (fun q => (a₅ X q, b₅ Y q, c₅ Y q - w₅ X q, d₅ X q + w₅ X q, -w₅ X q)) := by
      funext q; simp only [evalFlat, List.map_map, Function.comp_apply, lift5]
      refine List.map_congr_left fun r hr => evalVec7_applySym2 r (hg r hr) (tuple5 X Y q)
    have hR : (fun q => evalFlat f (tuple5 X Y q)) =
        (fun u => evalFlat f (lift5 u)) ∘ (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q, w₅ X q)) := by
      funext q; simp only [evalFlat, Function.comp_apply, lift5]
      refine List.map_congr_left fun r hr => by
        have h := hg r hr; simp only [symGuardVec, Bool.and_eq_true, beq_iff_eq] at h
        simp [tuple5, evalVec7, h.1, h.2]
    rw [hL, hR]
    have hlaw : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q, c₅ Y q - w₅ X q, d₅ X q + w₅ X q, -w₅ X q))
                                (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q, w₅ X q)) := by
      intro p
      have h1 := FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y)
        (fun u => (u.1, u.2.1, u.2.2.1 - u.2.2.2.2.2, u.2.2.2.1 + u.2.2.2.2.2, -u.2.2.2.2.2)) p
      have h2 := FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y)
        (fun u => (u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.2)) p
      exact h1.trans ((μ₄_sym2 μ₀ X Y p).trans h2.symm)
    exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp hlaw (fun u => evalFlat f (lift5 u)))
  | 3 =>
    let lift4 : (G × G × G × G) → Tuple7 G := fun u => (u.1, u.2.1, u.2.2.1, u.2.2.2, 0, 0, 0)
    have hL : (fun q => evalFlat (f.map (applySym 3)) (tuple5 X Y q)) =
        (fun u => evalFlat f (lift4 u)) ∘ (fun q => (d₅ X q, b₅ Y q, c₅ Y q, a₅ X q)) := by
      funext q; simp only [evalFlat, List.map_map, Function.comp_apply, lift4]
      refine List.map_congr_left fun r hr => evalVec7_applySym3 r (hg r hr) (tuple5 X Y q)
    have hR : (fun q => evalFlat f (tuple5 X Y q)) =
        (fun u => evalFlat f (lift4 u)) ∘ (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q)) := by
      funext q; simp only [evalFlat, Function.comp_apply, lift4]
      refine List.map_congr_left fun r hr => by
        have h := hg r hr; simp only [symGuardVec, Bool.and_eq_true, beq_iff_eq] at h
        simp [tuple5, evalVec7, h.1.1, h.1.2, h.2]
    rw [hL, hR]
    have hlaw : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (d₅ X q, b₅ Y q, c₅ Y q, a₅ X q))
                                (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q)) := by
      intro p
      have h1 := FinProb.sameLaw_comp (μ₅_abcd_sameLaw μ₀ X Y) (fun u => (u.2.2.2, u.2.1, u.2.2.1, u.1)) p
      exact h1.trans ((μ₂_sym_ad μ₀ X Y p).trans (μ₅_abcd_sameLaw μ₀ X Y p).symm)
    exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp hlaw (fun u => evalFlat f (lift4 u)))
  | 4 =>
    let lift4 : (G × G × G × G) → Tuple7 G := fun u => (u.1, u.2.1, u.2.2.1, u.2.2.2, 0, 0, 0)
    have hL : (fun q => evalFlat (f.map (applySym 4)) (tuple5 X Y q)) =
        (fun u => evalFlat f (lift4 u)) ∘ (fun q => (a₅ X q, c₅ Y q, b₅ Y q, d₅ X q)) := by
      funext q; simp only [evalFlat, List.map_map, Function.comp_apply, lift4]
      refine List.map_congr_left fun r hr => evalVec7_applySym4 r (hg r hr) (tuple5 X Y q)
    have hR : (fun q => evalFlat f (tuple5 X Y q)) =
        (fun u => evalFlat f (lift4 u)) ∘ (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q)) := by
      funext q; simp only [evalFlat, Function.comp_apply, lift4]
      refine List.map_congr_left fun r hr => by
        have h := hg r hr; simp only [symGuardVec, Bool.and_eq_true, beq_iff_eq] at h
        simp [tuple5, evalVec7, h.1.1, h.1.2, h.2]
    rw [hL, hR]
    have hlaw : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, c₅ Y q, b₅ Y q, d₅ X q))
                                (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q)) := by
      intro p
      have h1 := FinProb.sameLaw_comp (μ₅_abcd_sameLaw μ₀ X Y) (fun u => (u.1, u.2.2.1, u.2.1, u.2.2.2)) p
      exact h1.trans ((μ₂_sym_bc μ₀ X Y p).trans (μ₅_abcd_sameLaw μ₀ X Y p).symm)
    exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp hlaw (fun u => evalFlat f (lift4 u)))
  | n + 5 =>
    cases f with
    | nil => rfl
    | cons r _ =>
      have h := hg r (List.mem_cons_self)
      simp [symGuardVec] at h

/-! ### All 13 Vertices Have `SameLaw` as `(X, Y)` -> Difference-Injectivity Closure -/

lemma vertex_sameLaw (vIdx : Nat) (vx vy : Vec7) (hv : listGet? vertices vIdx = some (vx, vy)) :
    FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (evalVec7 vx (tuple5 X Y q), evalVec7 vy (tuple5 X Y q)))
                    μ₀ (fun ω => (X ω, Y ω)) := by
  have h5_ab : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q)) μ₀ (fun ω => (X ω, Y ω)) := fun p =>
    (FinProb.sameLaw_comp (μ₅_abcd_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1)) p).trans
      ((FinProb.sameLaw_comp (μ₂_abc_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1)) p).trans (μ₁_ab_sameLaw μ₀ X Y p))
  have h5_ac : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, c₅ Y q)) μ₀ (fun ω => (X ω, Y ω)) := fun p =>
    (FinProb.sameLaw_comp (μ₅_abcd_sameLaw μ₀ X Y) (fun u => (u.1, u.2.2.1)) p).trans
      ((FinProb.sameLaw_comp (μ₂_abc_sameLaw μ₀ X Y) (fun u => (u.1, u.2.2)) p).trans (μ₁_ac_sameLaw μ₀ X Y p))
  have h5_db : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (d₅ X q, b₅ Y q)) μ₀ (fun ω => (X ω, Y ω)) := fun p =>
    (FinProb.sameLaw_comp (μ₅_abcd_sameLaw μ₀ X Y) (fun u => (u.2.2.2, u.2.1)) p).trans
      ((FinProb.sameLaw_comp (μ₂_sym_ad μ₀ X Y) (fun u => (u.1, u.2.1)) p).trans
        ((FinProb.sameLaw_comp (μ₂_abc_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1)) p).trans (μ₁_ab_sameLaw μ₀ X Y p)))
  have h5_dc : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (d₅ X q, c₅ Y q)) μ₀ (fun ω => (X ω, Y ω)) := fun p =>
    (FinProb.sameLaw_comp (μ₅_abcd_sameLaw μ₀ X Y) (fun u => (u.2.2.2, u.2.2.1)) p).trans
      ((FinProb.sameLaw_comp (μ₂_sym_ad μ₀ X Y) (fun u => (u.1, u.2.2.1)) p).trans
        ((FinProb.sameLaw_comp (μ₂_abc_sameLaw μ₀ X Y) (fun u => (u.1, u.2.2)) p).trans (μ₁_ac_sameLaw μ₀ X Y p)))
  have h5_acw : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, c₅ Y q - w₅ X q)) μ₀ (fun ω => (X ω, Y ω)) := fun p =>
    (FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y) (fun u => (u.1, u.2.2.1 - u.2.2.2.2.2)) p).trans
      ((FinProb.sameLaw_comp (μ₄_sym2 μ₀ X Y) (fun u => (u.1, u.2.2.1)) p).trans
        ((FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y) (fun u => (u.1, u.2.2.1)) p).symm.trans (h5_ac p)))
  have h5_dwb : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (d₅ X q + w₅ X q, b₅ Y q)) μ₀ (fun ω => (X ω, Y ω)) := fun p =>
    (FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y) (fun u => (u.2.2.2.1 + u.2.2.2.2.2, u.2.1)) p).trans
      ((FinProb.sameLaw_comp (μ₄_sym2 μ₀ X Y) (fun u => (u.2.2.2.1, u.2.1)) p).trans
        ((FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y) (fun u => (u.2.2.2.1, u.2.1)) p).symm.trans (h5_db p)))
  have h5_dwcw : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (d₅ X q + w₅ X q, c₅ Y q - w₅ X q)) μ₀ (fun ω => (X ω, Y ω)) := fun p =>
    (FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y) (fun u => (u.2.2.2.1 + u.2.2.2.2.2, u.2.2.1 - u.2.2.2.2.2)) p).trans
      ((FinProb.sameLaw_comp (μ₄_sym2 μ₀ X Y) (fun u => (u.2.2.2.1, u.2.2.1)) p).trans
        ((FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y) (fun u => (u.2.2.2.1, u.2.2.1)) p).symm.trans (h5_dc p)))
  -- Now dispatch the 13 concrete entries of `vertices`:
  match vIdx with
  | 0 => simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩; simpa [evalVec7, tuple5] using h5_ab
  | 1 => simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩; simpa [evalVec7, tuple5] using h5_ac
  | 2 => simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩; simpa [evalVec7, tuple5] using h5_db
  | 3 => simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩; simpa [evalVec7, tuple5] using h5_dc
  | 4 =>
    simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩
    have h := FinProb.sameLaw_comp (μ₅_sym0 μ₀ X Y) (fun u => (u.1, u.2.1))
    intro p; convert (h p).trans (h5_ab p) using 2; funext q; simp [evalVec7, tuple5, sub_eq_add_neg]
  | 5 =>
    simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩
    have h := FinProb.sameLaw_comp (μ₅_sym0 μ₀ X Y) (fun u => (u.1, u.2.2.1))
    intro p; convert (h p).trans (h5_ac p) using 2; funext q; simp [evalVec7, tuple5]
  | 6 =>
    simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩
    have h := FinProb.sameLaw_comp (μ₅_sym0 μ₀ X Y) (fun u => (u.2.2.2.1, u.2.1))
    intro p; convert (h p).trans (h5_db p) using 2; funext q; simp [evalVec7, tuple5, sub_eq_add_neg]
  | 7 =>
    simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩
    intro p; convert h5_acw p using 2; funext q; simp [evalVec7, tuple5, sub_eq_add_neg]
  | 8 =>
    simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩
    intro p; convert h5_dwb p using 2; funext q; simp [evalVec7, tuple5]
  | 9 =>
    simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩
    intro p; convert h5_dwcw p using 2; funext q; simp [evalVec7, tuple5, sub_eq_add_neg]
  | 10 =>
    simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩
    have h := FinProb.sameLaw_comp (μ₅_sym0 μ₀ X Y) (fun u => (u.1, u.2.2.1 - u.2.2.2.2.2.1))
    intro p; convert (h p).trans (h5_acw p) using 2; funext q; simp [evalVec7, tuple5, sub_eq_add_neg]
  | 11 =>
    simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩
    have h := FinProb.sameLaw_comp (μ₅_sym0 μ₀ X Y) (fun u => (u.2.2.2.1 + u.2.2.2.2.2.1, u.2.1))
    intro p; convert (h p).trans (h5_dwb p) using 2; funext q; simp [evalVec7, tuple5, sub_eq_add_neg]
  | 12 =>
    simp [vertices, listGet?] at hv; rcases hv with ⟨rfl, rfl⟩
    have h := FinProb.sameLaw_comp (μ₅_sym0 μ₀ X Y) (fun u => (u.2.2.2.1 + u.2.2.2.2.2.1, u.2.2.1 - u.2.2.2.2.2.1))
    intro p; convert (h p).trans (h5_dwcw p) using 2; funext q; simp [evalVec7, tuple5, sub_eq_add_neg]
  | n + 13 => simp [vertices, listGet?] at hv

/-- If `(X, Y)` is difference-injective on `supp(μ₀)`, then every `FlatWitness` preserves `H` on `μ₅`! -/
lemma flatWitness_preserves_H
    (hdiff : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ → X ω₁ = X ω₂)
    (raw canon : List Vec7) (w : FlatWitness) (hw : checkFlatWitness raw canon w = true) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat raw (tuple5 X Y q)) =
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat canon (tuple5 X Y q)) := by
  simp only [checkFlatWitness, Bool.and_eq_true] at hw
  rcases hw with ⟨hm1, hstep⟩
  cases hds : checkDiffSteps raw w.diffSteps with
  | none => rw [hds] at hstep; cases hstep
  | some ext =>
    rw [hds] at hstep; dsimp only at hstep
    refine FinProb.H_eq_of_supp_equiv (μ₅ μ₀ X Y) _ _ ?_ ?_
    · intro q₁ q₂ hq₁ hq₂ hraw
      -- Step through checkDiffSteps to get evalFlat ext q₁ = evalFlat ext q₂!
      have hgo : ∀ (base : List Vec7) (steps : List (Nat × List Int)) (out : List Vec7),
          checkDiffSteps base steps = some out →
          evalFlat base (tuple5 X Y q₁) = evalFlat base (tuple5 X Y q₂) →
          evalFlat out (tuple5 X Y q₁) = evalFlat out (tuple5 X Y q₂) := by
        intro base steps
        induction steps generalizing base with
        | nil => intro out h1 hb; simp [checkDiffSteps] at h1; rwa [← h1]
        | cons st rest ih =>
          obtain ⟨vIdx, coeffs⟩ := st
          intro out h1 hb
          simp only [checkDiffSteps] at h1
          cases hv : listGet? vertices vIdx with
          | none => rw [hv] at h1; cases h1
          | some xy =>
            obtain ⟨vx, vy⟩ := xy
            rw [hv] at h1; dsimp only at h1
            split_ifs at h1 with hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            refine ih (base ++ [vx]) out h1 ?_
            simp only [evalFlat, List.map_append, List.map_singleton]
            have hbase : List.map (fun r => evalVec7 r (tuple5 X Y q₁)) base =
                List.map (fun r => evalVec7 r (tuple5 X Y q₂)) base := hb
            rw [hbase]
            congr 1; congr 1
            have hsub : evalVec7 vx (tuple5 X Y q₁) - evalVec7 vy (tuple5 X Y q₁) =
                evalVec7 vx (tuple5 X Y q₂) - evalVec7 vy (tuple5 X Y q₂) := by
              rw [← evalVec7_sub, ← evalVec7_sub, ← hc.2, evalVec7_linComb, evalVec7_linComb, hb]
            have hlaw := vertex_sameLaw μ₀ X Y vIdx vx vy hv
            have hp1 : 0 < FinProb.mass μ₀ (fun ω => (X ω, Y ω))
                (evalVec7 vx (tuple5 X Y q₁), evalVec7 vy (tuple5 X Y q₁)) := by
              rw [← hlaw]; exact (FinProb.mass_pos_iff _ _ _).mpr ⟨q₁, rfl, hq₁⟩
            have hp2 : 0 < FinProb.mass μ₀ (fun ω => (X ω, Y ω))
                (evalVec7 vx (tuple5 X Y q₂), evalVec7 vy (tuple5 X Y q₂)) := by
              rw [← hlaw]; exact (FinProb.mass_pos_iff _ _ _).mpr ⟨q₂, rfl, hq₂⟩
            rcases (FinProb.mass_pos_iff _ _ _).mp hp1 with ⟨ω₁, hω₁, hpos₁⟩
            rcases (FinProb.mass_pos_iff _ _ _).mp hp2 with ⟨ω₂, hω₂, hpos₂⟩
            rcases Prod.mk.inj hω₁ with ⟨hx1, hy1⟩
            rcases Prod.mk.inj hω₂ with ⟨hx2, hy2⟩
            rw [← hx1, ← hy1, ← hx2, ← hy2] at hsub
            rw [← hx1, ← hx2]
            exact hdiff ω₁ ω₂ hpos₁ hpos₂ hsub
      exact evalFlat_eq_of_checkMatEq w.m2 ext canon hstep _ _ (hgo raw w.diffSteps ext hds hraw)
    · intro q₁ q₂ _ _ hcan
      exact evalFlat_eq_of_checkMatEq w.m1 canon raw hm1 _ _ hcan

lemma orbitPath_preserves_H
    (hdiff : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ → X ω₁ = X ω₂)
    (cur target : List Vec7) (path : List (Nat × List Vec7 × FlatWitness))
    (hp : checkOrbitPath cur target path = true) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat cur (tuple5 X Y q)) =
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat target (tuple5 X Y q)) := by
  induction path generalizing cur with
  | nil =>
    simp only [checkOrbitPath, beq_iff_eq] at hp
    rw [hp]
  | cons step rest ih =>
    obtain ⟨sIdx, nxt, wit⟩ := step
    simp only [checkOrbitPath, Bool.and_eq_true] at hp
    rcases hp with ⟨⟨⟨_, hg⟩, hw⟩, hrest⟩
    have h1 := (sym_preserves_H μ₀ X Y sIdx cur hg).symm
    have h2 := flatWitness_preserves_H μ₀ X Y hdiff (cur.map (applySym sIdx)) nxt wit hw
    exact h1.trans (h2.trans (ih nxt hrest))

/-- Orbit entropy function `hOrbit oid = H(evalFlat orbitReps[oid])`! -/
noncomputable def hOrbit (oid : Nat) : ℝ :=
  match listGet? orbitReps oid with
  | none => 0
  | some rep => FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat rep (tuple5 X Y q))

lemma listGet_mem_all {α : Type*} (l : List α) (p : α → Bool) (hall : l.all p = true)
    (i : Nat) (x : α) (hg : listGet? l i = some x) : p x = true := by
  induction l generalizing i with
  | nil => cases hg
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases i with
    | zero => simp [listGet?] at hg; subst hg; exact hall.1
    | succ i' => exact ih hall.2 i' hg

lemma listGet_lt_length {α : Type*} (l : List α) (i : Nat) (x : α) (h : listGet? l i = some x) :
    i < l.length := by
  induction l generalizing i with
  | nil => cases h
  | cons _ tl ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i' => exact Nat.succ_lt_succ (ih i' h)

lemma listGet_mem_drop_take {α : Type*} (l : List α) (lo hi i : Nat) (x : α)
    (hlo : lo ≤ i) (hhi : i < hi) (hg : listGet? l i = some x) :
    x ∈ (l.drop lo).take (hi - lo) := by
  have h1 : ∀ (l' : List α) (d k : Nat) (y : α), listGet? l' (d + k) = some y → listGet? (l'.drop d) k = some y := by
    intro l'; induction l' with
    | nil => intro d k y h; cases d <;> cases h
    | cons hd tl ih =>
      intro d k y h
      cases d with
      | zero => simpa using h
      | succ d' =>
        have h' : listGet? tl (d' + k) = some y := by simpa [Nat.succ_add, listGet?] using h
        simpa [List.drop_succ_cons] using ih d' k y h'
  have h2 : ∀ (l' : List α) (n k : Nat) (y : α), k < n → listGet? l' k = some y → y ∈ l'.take n := by
    intro l'; induction l' with
    | nil => intro n k y _ h; cases h
    | cons hd tl ih =>
      intro n k y hk h
      cases n with
      | zero => omega
      | succ n' =>
        cases k with
        | zero => simp [listGet?] at h; subst h; simp
        | succ k' => exact List.mem_cons_of_mem _ (ih n' k' y (by omega) h)
  have hdrop : listGet? (l.drop lo) (i - lo) = some x := h1 l lo (i - lo) x (by rwa [Nat.add_sub_of_le hlo])
  exact h2 (l.drop lo) (hi - lo) (i - lo) x (by omega) hdrop

lemma rawFlats_all_valid (rid : Nat) (re : RawEntry) (hre : listGet? rawFlats rid = some re) :
    checkRawEntry re = true := by
  have hvalid := all_raw_flat_closure_witnesses_valid
  simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
  have hlt366 : rid < 366 := hvalid.1.1.1.1.1.1 ▸ listGet_lt_length rawFlats rid re hre
  have hrng : ∀ lo hi, checkRawRange lo hi = true → lo ≤ rid → rid < hi → checkRawEntry re = true := by
    intro lo hi hchk hlo hhi
    unfold checkRawRange at hchk
    rw [List.all_eq_true] at hchk
    exact hchk re (listGet_mem_drop_take rawFlats lo hi rid re hlo hhi hre)
  by_cases h1 : rid < 64
  · exact hrng 0 64 hvalid.1.1.1.1.1.2 (Nat.zero_le _) h1
  · by_cases h2 : rid < 128
    · exact hrng 64 128 hvalid.1.1.1.1.2 (by omega) h2
    · by_cases h3 : rid < 192
      · exact hrng 128 192 hvalid.1.1.1.2 (by omega) h3
      · by_cases h4 : rid < 256
        · exact hrng 192 256 hvalid.1.1.2 (by omega) h4
        · by_cases h5 : rid < 320
          · exact hrng 256 320 hvalid.1.2 (by omega) h5
          · exact hrng 320 366 hvalid.2 (by omega) hlt366

lemma raw_H_eq_orbit
    (hdiff : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ → X ω₁ = X ω₂)
    (rid oid : Nat) (vs : List Vec7)
    (hv : rawVecs rid = some vs) (ho : rawOrbitId rid = some oid) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vs (tuple5 X Y q)) = hOrbit μ₀ X Y oid := by
  unfold rawVecs at hv
  unfold rawOrbitId at ho
  cases hre : listGet? rawFlats rid with
  | none => rw [hre] at hv; cases hv
  | some re =>
    rw [hre] at hv ho; dsimp only at hv ho
    simp only [Option.some.injEq] at hv; subst hv
    cases hce : listGet? canonFlats re.canonId with
    | none => rw [hce] at ho; cases ho
    | some ce =>
      rw [hce] at ho; dsimp only at ho
      simp only [Option.some.injEq] at ho; subst ho
      have hre_ok : checkRawEntry re = true := rawFlats_all_valid rid re hre
      have hce_ok : checkCanonEntry ce = true :=
        listGet_mem_all canonFlats checkCanonEntry all_canon_flat_orbit_witnesses_valid re.canonId ce hce
      unfold checkRawEntry at hre_ok
      rw [hce] at hre_ok
      unfold checkCanonEntry at hce_ok
      unfold hOrbit
      cases hrep : listGet? orbitReps ce.orbitId with
      | none => rw [hrep] at hce_ok; cases hce_ok
      | some rep =>
        rw [hrep] at hce_ok
        have h1 := flatWitness_preserves_H μ₀ X Y hdiff re.raw ce.flat re.wit hre_ok
        have h2 := orbitPath_preserves_H μ₀ X Y hdiff ce.flat rep ce.path hce_ok
        exact h1.trans h2

/-! ### Exact Conditional Independence `ciDef 0..4` on `μ₅` -/

lemma evalFlat_append (f₁ f₂ : List Vec7) (g : Tuple7 G) :
    evalFlat (f₁ ++ f₂) g = evalFlat f₁ g ++ evalFlat f₂ g := List.map_append

lemma H_evalFlat_append (f₁ f₂ : List Vec7) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (f₁ ++ f₂) (tuple5 X Y q)) =
    FinProb.H (μ₅ μ₀ X Y) (fun q => (evalFlat f₁ (tuple5 X Y q), evalFlat f₂ (tuple5 X Y q))) := by
  refine FinProb.H_eq_of_supp_equiv _ _ _ ?_ ?_
  · intro q₁ q₂ _ _ h
    simp only [evalFlat_append] at h
    have hlen : (evalFlat f₁ (tuple5 X Y q₁)).length = (evalFlat f₁ (tuple5 X Y q₂)).length := by
      simp [evalFlat]
    rcases List.append_inj h hlen with ⟨h1, h2⟩
    exact Prod.ext h1 h2
  · intro q₁ q₂ _ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    simp [evalFlat_append, h1, h2]

lemma H_evalFlat_append3 (f₁ f₂ f₃ : List Vec7) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (f₁ ++ f₂ ++ f₃) (tuple5 X Y q)) =
    FinProb.H (μ₅ μ₀ X Y) (fun q => ((evalFlat f₁ (tuple5 X Y q), evalFlat f₂ (tuple5 X Y q)), evalFlat f₃ (tuple5 X Y q))) := by
  rw [H_evalFlat_append]
  refine FinProb.H_eq_of_supp_equiv _ _ _ ?_ ?_
  · intro q₁ q₂ _ _ h
    rcases Prod.mk.inj h with ⟨h12, h3⟩
    simp only [evalFlat_append] at h12
    have hlen : (evalFlat f₁ (tuple5 X Y q₁)).length = (evalFlat f₁ (tuple5 X Y q₂)).length := by
      simp [evalFlat]
    rcases List.append_inj h12 hlen with ⟨h1, h2⟩
    exact Prod.ext (Prod.ext h1 h2) h3
  · intro q₁ q₂ _ _ h
    rcases Prod.mk.inj h with ⟨h12, h3⟩
    rcases Prod.mk.inj h12 with ⟨h1, h2⟩
    exact Prod.ext (by simp [evalFlat_append, h1, h2]) h3

/-- Helper for `ciDef 0` conditional independence on `μ₅`. -/
private lemma ciDef_zero_0 (vx vy vz : List Vec7) (hci : ciDef 0 = some (vx, vy, vz)) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vz) (tuple5 X Y q)) +
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vy ++ vz) (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vz (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vy ++ vz) (tuple5 X Y q)) = 0 := by
  have h5_abc : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q, c₅ Y q))
                                (μ₁ μ₀ X) (fun q => (a₁ X q, b₁ Y q, c₁ Y q)) := fun p =>
    (FinProb.sameLaw_comp (μ₅_abcd_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1, u.2.2.1)) p).trans (μ₂_abc_sameLaw μ₀ X Y p)
  simp [ciDef] at hci; rcases hci with ⟨rfl, rfl, rfl⟩
  have heq : ∀ (f : List Vec7) {β : Type u} (φ : (G × G × G) → β),
      (∀ g₁ g₂, evalFlat f (g₁.1, g₁.2.1, g₁.2.2, 0, 0, 0, 0) = evalFlat f (g₂.1, g₂.2.1, g₂.2.2, 0, 0, 0, 0) ↔ φ g₁ = φ g₂) →
      (∀ g : Tuple7 G, evalFlat f g = evalFlat f (g.1, g.2.1, g.2.2.1, 0, 0, 0, 0)) →
      FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat f (tuple5 X Y q)) =
      FinProb.H (μ₁ μ₀ X) (fun q => φ (a₁ X q, b₁ Y q, c₁ Y q)) := by
    intro f β φ hφ hdep
    have hA : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat f (tuple5 X Y q)) =
        FinProb.H (μ₅ μ₀ X Y) (fun q => φ (a₅ X q, b₅ Y q, c₅ Y q)) := by
      refine FinProb.H_eq_of_supp_equiv _ _ _ ?_ ?_
      · intro q₁ q₂ _ _ h; rw [hdep (tuple5 X Y q₁), hdep (tuple5 X Y q₂)] at h; exact (hφ _ _).mp h
      · intro q₁ q₂ _ _ h; rw [hdep (tuple5 X Y q₁), hdep (tuple5 X Y q₂)]; exact (hφ _ _).mpr h
    rw [hA]; exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp h5_abc φ)
  rw [heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩] ++ [⟨1,0,0,0,0,0,0⟩]) (fun u => (u.2.1, u.1))
        (fun ⟨a,b,c⟩ ⟨a',b',c'⟩ => by simp [evalFlat, evalVec7]) (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩] ++ [⟨1,0,0,0,0,0,0⟩]) (fun u => (u.2.2, u.1))
        (fun ⟨a,b,c⟩ ⟨a',b',c'⟩ => by simp [evalFlat, evalVec7]) (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq [⟨1,0,0,0,0,0,0⟩] (fun u => u.1)
        (fun ⟨a,b,c⟩ ⟨a',b',c'⟩ => by simp [evalFlat, evalVec7]) (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩] ++ [⟨1,0,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩] ++ [⟨1,0,0,0,0,0,0⟩]) (fun u => ((u.2.1, u.2.2), u.1))
        (fun ⟨a,b,c⟩ ⟨a',b',c'⟩ => by simp [evalFlat, evalVec7]; tauto) (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7])]
  exact FinProb.condCopy_cmi_zero μ₀ X Y Y

/-- Helper for `ciDef 1` conditional independence on `μ₅`. -/
private lemma ciDef_zero_1 (vx vy vz : List Vec7) (hci : ciDef 1 = some (vx, vy, vz)) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vz) (tuple5 X Y q)) +
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vy ++ vz) (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vz (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vy ++ vz) (tuple5 X Y q)) = 0 := by
  simp [ciDef] at hci; rcases hci with ⟨rfl, rfl, rfl⟩
  have heq : ∀ (f : List Vec7) {β : Type u} (φ : (G × G × G × G) → β),
      (∀ g₁ g₂, evalFlat f (g₁.1, g₁.2.1, g₁.2.2.1, g₁.2.2.2, 0, 0, 0) = evalFlat f (g₂.1, g₂.2.1, g₂.2.2.1, g₂.2.2.2, 0, 0, 0) ↔ φ g₁ = φ g₂) →
      (∀ g : Tuple7 G, evalFlat f g = evalFlat f (g.1, g.2.1, g.2.2.1, g.2.2.2.1, 0, 0, 0)) →
      FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat f (tuple5 X Y q)) =
      FinProb.H (μ₂ μ₀ X Y) (fun q => φ (a₂ X q, b₂ Y q, c₂ Y q, d₂ X q)) := by
    intro f β φ hφ hdep
    have hA : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat f (tuple5 X Y q)) =
        FinProb.H (μ₅ μ₀ X Y) (fun q => φ (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q)) := by
      refine FinProb.H_eq_of_supp_equiv _ _ _ ?_ ?_
      · intro q₁ q₂ _ _ h; rw [hdep (tuple5 X Y q₁), hdep (tuple5 X Y q₂)] at h; exact (hφ _ _).mp h
      · intro q₁ q₂ _ _ h; rw [hdep (tuple5 X Y q₁), hdep (tuple5 X Y q₂)]; exact (hφ _ _).mpr h
    rw [hA]; exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp (μ₅_abcd_sameLaw μ₀ X Y) φ)
  rw [heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩] ++ [⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩]) (fun u => (u.1, (u.2.1, u.2.2.1)))
        (fun ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ => by simp [evalFlat, evalVec7]; tauto) (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq ([⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩] ++ [⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩]) (fun u => (u.2.2.2, (u.2.1, u.2.2.1)))
        (fun ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ => by simp [evalFlat, evalVec7]; tauto) (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq [⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩] (fun u => (u.2.1, u.2.2.1))
        (fun ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ => by simp [evalFlat, evalVec7]) (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩] ++ [⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩] ++ [⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩])
        (fun u => ((u.1, u.2.2.2), (u.2.1, u.2.2.1)))
        (fun ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ => by simp [evalFlat, evalVec7]; tauto) (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7])]
  exact FinProb.condCopy_cmi_zero (μ₁ μ₀ X) (fun q => (b₁ Y q, c₁ Y q)) (a₁ X) (a₁ X)

/-- Helper for `ciDef 2` conditional independence on `μ₅`. -/
private lemma ciDef_zero_2 (vx vy vz : List Vec7) (hci : ciDef 2 = some (vx, vy, vz)) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vz) (tuple5 X Y q)) +
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vy ++ vz) (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vz (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vy ++ vz) (tuple5 X Y q)) = 0 := by
  have h5_abcdt : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q, t₅ X q))
                                  (μ₃ μ₀ X Y) (fun q => (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) := fun p =>
    (FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1)) p).trans
      (μ₄_abcdt_sameLaw μ₀ X Y p)
  simp [ciDef] at hci; rcases hci with ⟨rfl, rfl, rfl⟩
  have heq : ∀ (f : List Vec7) {β : Type u} (φ : (G × G × G × G × G) → β),
      (∀ g₁ g₂, evalFlat f (g₁.1, g₁.2.1, g₁.2.2.1, g₁.2.2.2.1, g₁.2.2.2.2, 0, 0) = evalFlat f (g₂.1, g₂.2.1, g₂.2.2.1, g₂.2.2.2.1, g₂.2.2.2.2, 0, 0) ↔ φ g₁ = φ g₂) →
      (∀ g : Tuple7 G, evalFlat f g = evalFlat f (g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, 0, 0)) →
      FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat f (tuple5 X Y q)) =
      FinProb.H (μ₃ μ₀ X Y) (fun q => φ (a₃ X q, b₃ Y q, c₃ Y q, d₃ X q, t₃ X q)) := by
    intro f β φ hφ hdep
    have hA : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat f (tuple5 X Y q)) =
        FinProb.H (μ₅ μ₀ X Y) (fun q => φ (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q, t₅ X q)) := by
      refine FinProb.H_eq_of_supp_equiv _ _ _ ?_ ?_
      · intro q₁ q₂ _ _ h; rw [hdep (tuple5 X Y q₁), hdep (tuple5 X Y q₂)] at h; exact (hφ _ _).mp h
      · intro q₁ q₂ _ _ h; rw [hdep (tuple5 X Y q₁), hdep (tuple5 X Y q₂)]; exact (hφ _ _).mpr h
    rw [hA]; exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp h5_abcdt φ)
  rw [heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩] ++ [⟨1,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩])
        (fun u => (u.1, (u.1 + u.2.1, u.2.2.1, u.2.2.2.1)))
        (fun ⟨a,b,c,d,t⟩ ⟨a',b',c',d',t'⟩ => by
          simp only [evalFlat, evalVec7, List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq,
            one_zsmul, zero_zsmul, add_zero, zero_add, List.cons_append, List.nil_append]
          constructor
          · rintro ⟨rfl, rfl, rfl, rfl, _⟩; exact ⟨rfl, rfl, rfl, rfl⟩
          · rintro ⟨rfl, hs, rfl, rfl⟩
            have hb : b = b' := add_left_cancel hs
            subst hb; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq ([⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩] ++ [⟨1,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩])
        (fun u => (u.1 + u.2.2.2.2, (u.1 + u.2.1, u.2.2.1, u.2.2.2.1)))
        (fun ⟨a,b,c,d,t⟩ ⟨a',b',c',d',t'⟩ => by
          simp only [evalFlat, evalVec7, List.map_cons, List.map_nil, List.cons.injEq, and_true, Prod.mk.injEq,
            one_zsmul, neg_zsmul, zero_zsmul, add_zero, zero_add, List.cons_append, List.nil_append]
          constructor
          · rintro ⟨h1, h2, rfl, rfl, hs, _⟩; exact ⟨h1, hs, rfl, rfl⟩
          · rintro ⟨h1, hs, rfl, rfl⟩
            have h2 : b + -t = b' + -t' := by
              have := congrArg₂ (· - ·) hs h1
              calc b + -t = (a + b) - (a + t) := by abel
              _ = (a' + b') - (a' + t') := this
              _ = b' + -t' := by abel
            exact ⟨h1, h2, rfl, rfl, hs, rfl, rfl⟩)
        (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq [⟨1,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩]
        (fun u => (u.1 + u.2.1, u.2.2.1, u.2.2.2.1))
        (fun ⟨a,b,c,d,t⟩ ⟨a',b',c',d',t'⟩ => by simp [evalFlat, evalVec7])
        (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩] ++
           [⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩] ++
           [⟨1,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩])
        (fun u => ((u.1, u.1 + u.2.2.2.2), (u.1 + u.2.1, u.2.2.1, u.2.2.2.1)))
        (fun ⟨a,b,c,d,t⟩ ⟨a',b',c',d',t'⟩ => by
          have heval : ∀ (a₀ b₀ c₀ d₀ t₀ : G),
              evalFlat ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩] ++
                        [⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩] ++
                        [⟨1,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩]) (a₀, b₀, c₀, d₀, t₀, 0, 0) =
              [a₀, b₀, c₀, d₀, a₀ + t₀, b₀ + -t₀, c₀, d₀, a₀ + b₀, c₀, d₀] := by
            intro a₀ b₀ c₀ d₀ t₀
            simp only [evalFlat, evalVec7, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              one_zsmul, neg_zsmul, zero_zsmul, add_zero, zero_add]
          rw [heval, heval]
          simp only [List.cons.injEq, and_true, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl, rfl, h1, _⟩; exact ⟨⟨rfl, h1⟩, ⟨rfl, rfl, rfl⟩⟩
          · rintro ⟨⟨rfl, h1⟩, ⟨hs, rfl, rfl⟩⟩
            have hb : b = b' := add_left_cancel hs
            subst hb
            have ht : t = t' := add_left_cancel h1
            subst ht; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7])]
  have hcongr : (fun q : Ω₃ Ω₀ => (a₃ X q + t₃ X q, (a₃ X q + b₃ Y q, c₃ Y q, d₃ X q))) =
      (fun q : Ω₃ Ω₀ => (a₂ X q.2, (a₂ X q.1 + b₂ Y q.1, c₂ Y q.1, d₂ X q.1))) := by
    funext q; simp [a₃, b₃, c₃, d₃, t₃, add_sub_cancel]
  have hcongr2 : (fun q : Ω₃ Ω₀ => ((a₃ X q, a₃ X q + t₃ X q), (a₃ X q + b₃ Y q, c₃ Y q, d₃ X q))) =
      (fun q : Ω₃ Ω₀ => ((a₂ X q.1, a₂ X q.2), (a₂ X q.1 + b₂ Y q.1, c₂ Y q.1, d₂ X q.1))) := by
    funext q; simp [a₃, b₃, c₃, d₃, t₃, add_sub_cancel]
  rw [hcongr, hcongr2]
  exact FinProb.condCopy_cmi_zero (μ₂ μ₀ X Y) (fun q => (a₂ X q + b₂ Y q, c₂ Y q, d₂ X q)) (a₂ X) (a₂ X)

/-- Helper for `ciDef 3` conditional independence on `μ₅`. -/
private lemma ciDef_zero_3 (vx vy vz : List Vec7) (hci : ciDef 3 = some (vx, vy, vz)) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vz) (tuple5 X Y q)) +
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vy ++ vz) (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vz (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vy ++ vz) (tuple5 X Y q)) = 0 := by
  simp [ciDef] at hci; rcases hci with ⟨rfl, rfl, rfl⟩
  have heq : ∀ (f : List Vec7) {β : Type u} (φ : (G × G × G × G × G × G) → β),
      (∀ g₁ g₂, evalFlat f (g₁.1, g₁.2.1, g₁.2.2.1, g₁.2.2.2.1, g₁.2.2.2.2.1, g₁.2.2.2.2.2, 0) = evalFlat f (g₂.1, g₂.2.1, g₂.2.2.1, g₂.2.2.2.1, g₂.2.2.2.2.1, g₂.2.2.2.2.2, 0) ↔ φ g₁ = φ g₂) →
      (∀ g : Tuple7 G, evalFlat f g = evalFlat f (g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1, 0)) →
      FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat f (tuple5 X Y q)) =
      FinProb.H (μ₄ μ₀ X Y) (fun q => φ (a₄ X q, b₄ Y q, c₄ Y q, d₄ X q, t₄ X q, w₄ X q)) := by
    intro f β φ hφ hdep
    have hA : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat f (tuple5 X Y q)) =
        FinProb.H (μ₅ μ₀ X Y) (fun q => φ (a₅ X q, b₅ Y q, c₅ Y q, d₅ X q, t₅ X q, w₅ X q)) := by
      refine FinProb.H_eq_of_supp_equiv _ _ _ ?_ ?_
      · intro q₁ q₂ _ _ h; rw [hdep (tuple5 X Y q₁), hdep (tuple5 X Y q₂)] at h; exact (hφ _ _).mp h
      · intro q₁ q₂ _ _ h; rw [hdep (tuple5 X Y q₁), hdep (tuple5 X Y q₂)]; exact (hφ _ _).mpr h
    rw [hA]; exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp (μ₅_abcdtw_sameLaw μ₀ X Y) φ)
  rw [heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩, ⟨0,0,0,0,1,0,0⟩] ++
           [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩])
        (fun u => ((u.2.2.2.1, u.2.2.2.2.1), (u.2.2.1 + u.2.2.2.1, u.1, u.2.1)))
        (fun ⟨a,b,c,d,t,w⟩ ⟨a',b',c',d',t',w'⟩ => by
          have heval : ∀ (a₀ b₀ c₀ d₀ t₀ w₀ : G),
              evalFlat ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩, ⟨0,0,0,0,1,0,0⟩] ++
                        [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩]) (a₀, b₀, c₀, d₀, t₀, w₀, 0) =
              [a₀, b₀, c₀, d₀, t₀, c₀ + d₀, a₀, b₀] := by
            intro a₀ b₀ c₀ d₀ t₀ w₀
            simp only [evalFlat, evalVec7, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              one_zsmul, zero_zsmul, add_zero, zero_add]
          rw [heval, heval]
          simp only [List.cons.injEq, and_true, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl, rfl, rfl, _⟩; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
          · rintro ⟨⟨rfl, rfl⟩, ⟨hs, rfl, rfl⟩⟩
            have hc : c = c' := add_right_cancel hs
            subst hc; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,(-1),0⟩, ⟨0,0,0,1,0,1,0⟩] ++
           [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩])
        (fun u => (u.2.2.2.1 + u.2.2.2.2.2, (u.2.2.1 + u.2.2.2.1, u.1, u.2.1)))
        (fun ⟨a,b,c,d,t,w⟩ ⟨a',b',c',d',t',w'⟩ => by
          have heval : ∀ (a₀ b₀ c₀ d₀ t₀ w₀ : G),
              evalFlat ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,(-1),0⟩, ⟨0,0,0,1,0,1,0⟩] ++
                        [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩]) (a₀, b₀, c₀, d₀, t₀, w₀, 0) =
              [a₀, b₀, c₀ + -w₀, d₀ + w₀, c₀ + d₀, a₀, b₀] := by
            intro a₀ b₀ c₀ d₀ t₀ w₀
            simp only [evalFlat, evalVec7, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              one_zsmul, neg_zsmul, zero_zsmul, add_zero, zero_add]
          rw [heval, heval]
          simp only [List.cons.injEq, and_true, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, h1, h2, hs, _⟩; exact ⟨h2, hs, rfl, rfl⟩
          · rintro ⟨h2, hs, rfl, rfl⟩
            have h1 : c + -w = c' + -w' := by
              have := congrArg₂ (· - ·) hs h2
              calc c + -w = (c + d) - (d + w) := by abel
              _ = (c' + d') - (d' + w') := this
              _ = c' + -w' := by abel
            exact ⟨rfl, rfl, h1, h2, hs, rfl, rfl⟩)
        (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩]
        (fun u => (u.2.2.1 + u.2.2.2.1, u.1, u.2.1))
        (fun ⟨a,b,c,d,t,w⟩ ⟨a',b',c',d',t',w'⟩ => by simp [evalFlat, evalVec7])
        (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7]),
      heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩, ⟨0,0,0,0,1,0,0⟩] ++
           [⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,(-1),0⟩, ⟨0,0,0,1,0,1,0⟩] ++
           [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩])
        (fun u => (((u.2.2.2.1, u.2.2.2.2.1), u.2.2.2.1 + u.2.2.2.2.2), (u.2.2.1 + u.2.2.2.1, u.1, u.2.1)))
        (fun ⟨a,b,c,d,t,w⟩ ⟨a',b',c',d',t',w'⟩ => by
          have heval : ∀ (a₀ b₀ c₀ d₀ t₀ w₀ : G),
              evalFlat ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩, ⟨0,0,0,0,1,0,0⟩] ++
                        [⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,(-1),0⟩, ⟨0,0,0,1,0,1,0⟩] ++
                        [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩]) (a₀, b₀, c₀, d₀, t₀, w₀, 0) =
              [a₀, b₀, c₀, d₀, t₀, a₀, b₀, c₀ + -w₀, d₀ + w₀, c₀ + d₀, a₀, b₀] := by
            intro a₀ b₀ c₀ d₀ t₀ w₀
            simp only [evalFlat, evalVec7, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              one_zsmul, neg_zsmul, zero_zsmul, add_zero, zero_add]
          rw [heval, heval]
          simp only [List.cons.injEq, and_true, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl, rfl, rfl, _, _, _, h2, _⟩; exact ⟨⟨⟨rfl, rfl⟩, h2⟩, ⟨rfl, rfl, rfl⟩⟩
          · rintro ⟨⟨⟨rfl, rfl⟩, h2⟩, ⟨hs, rfl, rfl⟩⟩
            have hc : c = c' := add_right_cancel hs; subst hc
            have hw : w = w' := add_left_cancel h2; subst hw
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun ⟨a,b,c,d,t,w,z⟩ => by simp [evalFlat, evalVec7])]
  have hcongr1 : (fun q : Ω₄ Ω₀ => (d₄ X q + w₄ X q, (c₄ Y q + d₄ X q, a₄ X q, b₄ Y q))) =
      (fun q : Ω₄ Ω₀ => (d₃ X q.2, (c₃ Y q.1 + d₃ X q.1, a₃ X q.1, b₃ Y q.1))) := by
    funext q; simp [a₄, b₄, c₄, d₄, w₄, add_sub_cancel]
  have hcongr2 : (fun q : Ω₄ Ω₀ => (((d₄ X q, t₄ X q), d₄ X q + w₄ X q), (c₄ Y q + d₄ X q, a₄ X q, b₄ Y q))) =
      (fun q : Ω₄ Ω₀ => (((d₃ X q.1, t₃ X q.1), d₃ X q.2), (c₃ Y q.1 + d₃ X q.1, a₃ X q.1, b₃ Y q.1))) := by
    funext q; simp [a₄, b₄, c₄, d₄, t₄, w₄, add_sub_cancel]
  rw [hcongr1, hcongr2]
  exact FinProb.condCopy_cmi_zero (μ₃ μ₀ X Y) (fun q => (c₃ Y q + d₃ X q, a₃ X q, b₃ Y q)) (fun q => (d₃ X q, t₃ X q)) (d₃ X)

/-- Helper for `ciDef 4` conditional independence on `μ₅`. -/
private lemma ciDef_zero_4 (vx vy vz : List Vec7) (hci : ciDef 4 = some (vx, vy, vz)) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vz) (tuple5 X Y q)) +
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vy ++ vz) (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vz (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vy ++ vz) (tuple5 X Y q)) = 0 := by
  simp [ciDef] at hci; rcases hci with ⟨rfl, rfl, rfl⟩
  have heq : ∀ (f : List Vec7) {β : Type u} (φ : Tuple7 G → β),
      (∀ g₁ g₂, evalFlat f g₁ = evalFlat f g₂ ↔ φ g₁ = φ g₂) →
      FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat f (tuple5 X Y q)) =
      FinProb.H (μ₅ μ₀ X Y) (fun q => φ (tuple5 X Y q)) := by
    intro f β φ hφ
    refine FinProb.H_eq_of_supp_equiv _ _ _ (fun q₁ q₂ _ _ h => (hφ _ _).mp h) (fun q₁ q₂ _ _ h => (hφ _ _).mpr h)
  rw [heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩, ⟨0,0,0,0,1,0,0⟩, ⟨0,0,0,0,0,1,0⟩] ++
           [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩])
        (fun u => ((u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1), (u.2.2.1 + u.2.2.2.1, u.1 + u.2.2.2.2.1, u.2.1 - u.2.2.2.2.1)))
        (fun ⟨a,b,c,d,t,w,z⟩ ⟨a',b',c',d',t',w',z'⟩ => by
          have heval : ∀ (a₀ b₀ c₀ d₀ t₀ w₀ z₀ : G),
              evalFlat ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩, ⟨0,0,0,0,1,0,0⟩, ⟨0,0,0,0,0,1,0⟩] ++
                        [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩]) (a₀, b₀, c₀, d₀, t₀, w₀, z₀) =
              [a₀, b₀, c₀, d₀, t₀, w₀, c₀ + d₀, a₀ + t₀, b₀ + -t₀] := by
            intro a₀ b₀ c₀ d₀ t₀ w₀ z₀
            simp only [evalFlat, evalVec7, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              one_zsmul, neg_zsmul, zero_zsmul, add_zero, zero_add]
          rw [heval, heval]
          simp only [List.cons.injEq, and_true, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, _⟩; exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
          · rintro ⟨⟨rfl, rfl, rfl⟩, ⟨hs, hu, hv⟩⟩
            have hc : c = c' := add_right_cancel hs; subst hc
            have ha : a = a' := add_right_cancel hu; subst ha
            have hb : b = b' := sub_left_inj.mp hv; subst hb
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
      heq ([⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩, ⟨0,0,1,0,0,0,(-1)⟩, ⟨0,0,0,1,0,0,1⟩] ++
           [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩])
        (fun u => (u.2.2.2.1 + u.2.2.2.2.2.2, (u.2.2.1 + u.2.2.2.1, u.1 + u.2.2.2.2.1, u.2.1 - u.2.2.2.2.1)))
        (fun ⟨a,b,c,d,t,w,z⟩ ⟨a',b',c',d',t',w',z'⟩ => by
          have heval : ∀ (a₀ b₀ c₀ d₀ t₀ w₀ z₀ : G),
              evalFlat ([⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩, ⟨0,0,1,0,0,0,(-1)⟩, ⟨0,0,0,1,0,0,1⟩] ++
                        [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩]) (a₀, b₀, c₀, d₀, t₀, w₀, z₀) =
              [a₀ + t₀, b₀ + -t₀, c₀ + -z₀, d₀ + z₀, c₀ + d₀, a₀ + t₀, b₀ + -t₀] := by
            intro a₀ b₀ c₀ d₀ t₀ w₀ z₀
            simp only [evalFlat, evalVec7, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              one_zsmul, neg_zsmul, zero_zsmul, add_zero, zero_add]
          rw [heval, heval]
          simp only [List.cons.injEq, and_true, Prod.mk.injEq]
          constructor
          · rintro ⟨hu, hv, _, hz, hs, _⟩
            exact ⟨hz, hs, hu, by simpa [sub_eq_add_neg] using hv⟩
          · rintro ⟨hz, hs, hu, hv⟩
            have hcz : c + -z = c' + -z' := by
              have := congrArg₂ (· - ·) hs hz
              calc c + -z = (c + d) - (d + z) := by abel
              _ = (c' + d') - (d' + z') := this
              _ = c' + -z' := by abel
            exact ⟨hu, by simpa [sub_eq_add_neg] using hv, hcz, hz, hs, hu, by simpa [sub_eq_add_neg] using hv⟩),
      heq [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩]
        (fun u => (u.2.2.1 + u.2.2.2.1, u.1 + u.2.2.2.2.1, u.2.1 - u.2.2.2.2.1))
        (fun ⟨a,b,c,d,t,w,z⟩ ⟨a',b',c',d',t',w',z'⟩ => by
          simp [evalFlat, evalVec7, sub_eq_add_neg]),
      heq ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩, ⟨0,0,0,0,1,0,0⟩, ⟨0,0,0,0,0,1,0⟩] ++
           [⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩, ⟨0,0,1,0,0,0,(-1)⟩, ⟨0,0,0,1,0,0,1⟩] ++
           [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩])
        (fun u => (((u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1), u.2.2.2.1 + u.2.2.2.2.2.2),
                       (u.2.2.1 + u.2.2.2.1, u.1 + u.2.2.2.2.1, u.2.1 - u.2.2.2.2.1)))
        (fun ⟨a,b,c,d,t,w,z⟩ ⟨a',b',c',d',t',w',z'⟩ => by
          have heval : ∀ (a₀ b₀ c₀ d₀ t₀ w₀ z₀ : G),
              evalFlat ([⟨1,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0⟩, ⟨0,0,0,1,0,0,0⟩, ⟨0,0,0,0,1,0,0⟩, ⟨0,0,0,0,0,1,0⟩] ++
                        [⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩, ⟨0,0,1,0,0,0,(-1)⟩, ⟨0,0,0,1,0,0,1⟩] ++
                        [⟨0,0,1,1,0,0,0⟩, ⟨1,0,0,0,1,0,0⟩, ⟨0,1,0,0,(-1),0,0⟩]) (a₀, b₀, c₀, d₀, t₀, w₀, z₀) =
              [a₀, b₀, c₀, d₀, t₀, w₀, a₀ + t₀, b₀ + -t₀, c₀ + -z₀, d₀ + z₀, c₀ + d₀, a₀ + t₀, b₀ + -t₀] := by
            intro a₀ b₀ c₀ d₀ t₀ w₀ z₀
            simp only [evalFlat, evalVec7, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              one_zsmul, neg_zsmul, zero_zsmul, add_zero, zero_add]
          rw [heval, heval]
          simp only [List.cons.injEq, and_true, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, _, _, hz, _⟩
            exact ⟨⟨⟨rfl, rfl, rfl⟩, hz⟩, ⟨rfl, rfl, rfl⟩⟩
          · rintro ⟨⟨⟨rfl, rfl, rfl⟩, hz⟩, ⟨hs, hu, hv⟩⟩
            have hc : c = c' := add_right_cancel hs; subst hc
            have ha : a = a' := add_right_cancel hu; subst ha
            have hb : b = b' := sub_left_inj.mp hv; subst hb
            have hzeq : z = z' := add_left_cancel hz; subst hzeq
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)]
  have hcongr1 : (fun q : Ω₅ Ω₀ => (d₅ X q + z₅ X q, (c₅ Y q + d₅ X q, a₅ X q + t₅ X q, b₅ Y q - t₅ X q))) =
      (fun q : Ω₅ Ω₀ => (d₄ X q.2, (c₄ Y q.1 + d₄ X q.1, a₄ X q.1 + t₄ X q.1, b₄ Y q.1 - t₄ X q.1))) := by
    funext q; simp [a₅, b₅, c₅, d₅, t₅, z₅, add_sub_cancel]
  have hcongr2 : (fun q : Ω₅ Ω₀ => (((d₅ X q, t₅ X q, w₅ X q), d₅ X q + z₅ X q), (c₅ Y q + d₅ X q, a₅ X q + t₅ X q, b₅ Y q - t₅ X q))) =
      (fun q : Ω₅ Ω₀ => (((d₄ X q.1, t₄ X q.1, w₄ X q.1), d₄ X q.2), (c₄ Y q.1 + d₄ X q.1, a₄ X q.1 + t₄ X q.1, b₄ Y q.1 - t₄ X q.1))) := by
    funext q; simp [a₅, b₅, c₅, d₅, t₅, w₅, z₅, add_sub_cancel]
  simp only [tuple5]
  rw [hcongr1, hcongr2]
  exact FinProb.condCopy_cmi_zero (μ₄ μ₀ X Y) (fun q => (c₄ Y q + d₄ X q, a₄ X q + t₄ X q, b₄ Y q - t₄ X q))
    (fun q => (d₄ X q, t₄ X q, w₄ X q)) (d₄ X)

/-- All 5 `ciDef` conditional independences vanish identically on `μ₅`! -/
lemma ciDef_zero (idx : Nat) (vx vy vz : List Vec7) (hci : ciDef idx = some (vx, vy, vz)) :
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vz) (tuple5 X Y q)) +
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vy ++ vz) (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vz (tuple5 X Y q)) -
    FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vy ++ vz) (tuple5 X Y q)) = 0 := by
  match idx with
  | 0 => exact ciDef_zero_0 μ₀ X Y vx vy vz hci
  | 1 => exact ciDef_zero_1 μ₀ X Y vx vy vz hci
  | 2 => exact ciDef_zero_2 μ₀ X Y vx vy vz hci
  | 3 => exact ciDef_zero_3 μ₀ X Y vx vy vz hci
  | 4 => exact ciDef_zero_4 μ₀ X Y vx vy vz hci
  | _ + 5 => simp [ciDef] at hci

/-! ## Certificate Residual Accounting & Main Entropy Inequality -/

/-- Dot product of an orbit-coefficient array with `hOrbit`! -/
noncomputable def evalOrbitArr (arr : List Int) : ℝ :=
  (List.range arr.length).foldl
    (fun acc i => acc + ((listGet? arr i).getD 0 : ℝ) * hOrbit μ₀ X Y i) 0

lemma evalOrbitArr_go_shift (arr : List Int) (l : List Nat) (init : ℝ) :
    l.foldl (fun acc i => acc + ((listGet? arr i).getD 0 : ℝ) * hOrbit μ₀ X Y i) init =
    init + l.foldl (fun acc i => acc + ((listGet? arr i).getD 0 : ℝ) * hOrbit μ₀ X Y i) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + _), ih (((listGet? arr x).getD 0 : ℝ) * hOrbit μ₀ X Y x)]
    ring

lemma listAddAt_length (arr : List Int) (idx : Nat) (delta : Int) :
    (listAddAt arr idx delta).length = arr.length := by
  induction arr generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ i => simp [listAddAt, ih i]

lemma listGet_listAddAt (arr : List Int) (idx i : Nat) (delta : Int) :
    listGet? (listAddAt arr idx delta) i =
      if i = idx then (listGet? arr i).map (· + delta) else listGet? arr i := by
  induction arr generalizing idx i with
  | nil =>
    cases i <;> simp [listAddAt, listGet?]
  | cons x xs ih =>
    cases idx with
    | zero =>
      cases i with
      | zero => simp [listAddAt, listGet?]
      | succ i' => simp [listAddAt, listGet?]
    | succ idx' =>
      cases i with
      | zero => simp [listAddAt, listGet?]
      | succ i' =>
        simp only [listAddAt, listGet?, ih idx' i']
        by_cases h : i' = idx'
        · subst h; simp
        · simp [h]

lemma evalOrbitArr_listAddAt (arr : List Int) (oid : Nat) (delta : Int)
    (hlt : oid < arr.length) :
    evalOrbitArr μ₀ X Y (listAddAt arr oid delta) =
      evalOrbitArr μ₀ X Y arr + (delta : ℝ) * hOrbit μ₀ X Y oid := by
  unfold evalOrbitArr
  rw [listAddAt_length]
  -- Compare foldl over List.range arr.length!
  have hgen : ∀ (n : Nat),
      (List.range n).foldl (fun acc i => acc + ((listGet? (listAddAt arr oid delta) i).getD 0 : ℝ) * hOrbit μ₀ X Y i) 0 =
      (List.range n).foldl (fun acc i => acc + ((listGet? arr i).getD 0 : ℝ) * hOrbit μ₀ X Y i) 0 +
      if oid < n then (delta : ℝ) * hOrbit μ₀ X Y oid else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_cons, List.foldl_nil, ih, listGet_listAddAt]
      by_cases hm : m = oid
      · subst hm
        have hget : ∃ v, listGet? arr m = some v := by
          clear ih
          have hex : ∀ (l : List Int) (k : Nat), k < l.length → ∃ v, listGet? l k = some v := by
            intro l; induction l with
            | nil => intro k hk; simp at hk
            | cons x xs ih2 =>
              intro k hk
              cases k with
              | zero => exact ⟨x, rfl⟩
              | succ k' => exact ih2 k' (Nat.lt_of_succ_lt_succ hk)
          exact hex arr m hlt
        rcases hget with ⟨v, hv⟩
        have h1 : ¬(m < m) := Nat.lt_irrefl m
        have h2 : m < m + 1 := Nat.lt_succ_self m
        simp only [hv, Option.map_some, Option.getD_some, ↓reduceIte, h1, h2, add_zero]
        push_cast; ring
      · have hiff : (oid < m + 1) ↔ (oid < m) := by omega
        simp only [hm, ↓reduceIte, hiff]
        ring
  rw [hgen arr.length]
  simp [hlt]

lemma evalOrbitArr_addOrbit (arr : List Int) (rid : Nat) (delta : Int)
    (hlen : arr.length = orbitReps.length)
    (hdiff : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ → X ω₁ = X ω₂)
    (vs : List Vec7) (hv : rawVecs rid = some vs) :
    evalOrbitArr μ₀ X Y (addOrbit arr rid delta) =
      evalOrbitArr μ₀ X Y arr + (delta : ℝ) * FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vs (tuple5 X Y q)) ∧
    (addOrbit arr rid delta).length = orbitReps.length := by
  -- From rawVecs rid = some vs and all_raw_flat_closure_witnesses_valid + all_canon_flat_orbit_witnesses_valid,
  -- rawOrbitId rid = some oid with oid < orbitReps.length!
  have hoid_ex : ∃ oid, rawOrbitId rid = some oid ∧ oid < orbitReps.length := by
    unfold rawVecs at hv
    cases hre : listGet? rawFlats rid with
    | none => rw [hre] at hv; cases hv
    | some re =>
      have hre_ok : checkRawEntry re = true := rawFlats_all_valid rid re hre
      unfold checkRawEntry at hre_ok
      cases hce : listGet? canonFlats re.canonId with
      | none => rw [hce] at hre_ok; cases hre_ok
      | some ce =>
        have hce_ok := listGet_mem_all canonFlats checkCanonEntry all_canon_flat_orbit_witnesses_valid re.canonId ce hce
        unfold checkCanonEntry at hce_ok
        cases hrep : listGet? orbitReps ce.orbitId with
        | none => rw [hrep] at hce_ok; cases hce_ok
        | some rep =>
          exact ⟨ce.orbitId, by simp [rawOrbitId, hre, hce], listGet_lt_length orbitReps ce.orbitId rep hrep⟩
  rcases hoid_ex with ⟨oid, hoid, hlt_oid⟩
  unfold addOrbit
  rw [hoid]
  refine ⟨?_, by rw [listAddAt_length, hlen]⟩
  rw [evalOrbitArr_listAddAt μ₀ X Y arr oid delta (hlen ▸ hlt_oid)]
  rw [raw_H_eq_orbit μ₀ X Y hdiff rid oid vs hv hoid]

/-- Helper: relate `evalFlat (subs15[m-1])` to `proj (pack4 ...) m` when `checkSubs15 subs15 = true`! -/
lemma subs15_proj_eq (subs15 : List Nat) (hsubs : checkSubs15 subs15 = true) :
    ∃ (b0 b1 b2 b3 : List Vec7),
      ∀ (m : Nat), 1 ≤ m → m < 16 →
        ∃ (rid : Nat) (vs : List Vec7),
          listGet? subs15 (m - 1) = some rid ∧
          rawVecs rid = some vs ∧
          FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vs (tuple5 X Y q)) =
          FinProb.H (μ₅ μ₀ X Y) (proj (pack4
            (fun q => evalFlat b0 (tuple5 X Y q))
            (fun q => evalFlat b1 (tuple5 X Y q))
            (fun q => evalFlat b2 (tuple5 X Y q))
            (fun q => evalFlat b3 (tuple5 X Y q))) m) := by
  unfold checkSubs15 at hsubs
  split_ifs at hsubs with hlen
  have hlen15 : subs15.length = 15 := by simp at hlen; exact hlen
  cases hr1 : listGet? subs15 0 with | none => rw [hr1] at hsubs; cases hsubs | some r1 =>
  cases hr2 : listGet? subs15 1 with | none => rw [hr1, hr2] at hsubs; cases hsubs | some r2 =>
  cases hr4 : listGet? subs15 3 with | none => rw [hr1, hr2, hr4] at hsubs; cases hsubs | some r4 =>
  cases hr8 : listGet? subs15 7 with | none => rw [hr1, hr2, hr4, hr8] at hsubs; cases hsubs | some r8 =>
  rw [hr1, hr2, hr4, hr8] at hsubs; dsimp only at hsubs
  cases hb0 : rawVecs r1 with | none => rw [hb0] at hsubs; cases hsubs | some b0 =>
  cases hb1 : rawVecs r2 with | none => rw [hb0, hb1] at hsubs; cases hsubs | some b1 =>
  cases hb2 : rawVecs r4 with | none => rw [hb0, hb1, hb2] at hsubs; cases hsubs | some b2 =>
  cases hb3 : rawVecs r8 with | none => rw [hb0, hb1, hb2, hb3] at hsubs; cases hsubs | some b3 =>
  rw [hb0, hb1, hb2, hb3] at hsubs; dsimp only at hsubs
  refine ⟨b0, b1, b2, b3, fun m hm1 hm16 => ?_⟩
  have hgo : ∀ (cur : Nat) (rem : List Nat),
      checkSubs15.go b0 b1 b2 b3 cur rem = true →
      ∀ (k : Nat), k < rem.length →
        ∃ rid, listGet? rem k = some rid ∧
          rawVecs rid = some (
            (if ((cur + k) &&& 1) != 0 then b0 else []) ++
            (if ((cur + k) &&& 2) != 0 then b1 else []) ++
            (if ((cur + k) &&& 4) != 0 then b2 else []) ++
            (if ((cur + k) &&& 8) != 0 then b3 else [])) := by
    intro cur rem
    induction rem generalizing cur with
    | nil => intro _ k hk; simp at hk
    | cons hd tl ih =>
      intro h1 k hk
      simp only [checkSubs15.go, Bool.and_eq_true, beq_iff_eq] at h1
      cases k with
      | zero => exact ⟨hd, rfl, by simpa using h1.1⟩
      | succ k' =>
        rcases ih (cur + 1) h1.2 k' (Nat.lt_of_succ_lt_succ hk) with ⟨rid, hg, hr⟩
        exact ⟨rid, hg, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr⟩
  rcases hgo 1 subs15 hsubs (m - 1) (by omega) with ⟨rid, hget, hrv⟩
  have hm_eq : 1 + (m - 1) = m := by omega
  rw [hm_eq] at hrv
  refine ⟨rid, _, hget, hrv, ?_⟩
  refine FinProb.H_eq_of_supp_equiv (μ₅ μ₀ X Y) _ _ ?_ ?_
  · intro q₁ q₂ _ _ heq
    simp only [evalFlat_append] at heq
    have hlen_if : ∀ (c : Bool) (b : List Vec7),
        (evalFlat (if c then b else []) (tuple5 X Y q₁)).length =
        (evalFlat (if c then b else []) (tuple5 X Y q₂)).length := fun c b => by
      cases c <;> simp [evalFlat]
    rcases List.append_inj heq (by simp only [List.length_append, hlen_if]) with ⟨h012, h3⟩
    rcases List.append_inj h012 (by simp only [List.length_append, hlen_if]) with ⟨h01, h2⟩
    rcases List.append_inj h01 (hlen_if _ _) with ⟨h0, h1⟩
    rw [proj_eq_iff]
    intro idx hidx
    have hidx4 : ((List.range 16).all fun mm => (maskBits mm).all fun i => i == 0 || i == 1 || i == 2 || i == 3) = true := by decide
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hidx4
    have hbit := (mem_maskBits_iff m idx).mp hidx |>.2
    rcases hidx4 m hm16 idx hidx with ((rfl | rfl) | rfl) | rfl
    · have hb : ((m &&& 1) != 0) = true := hbit
      simp only [hb, ↓reduceIte] at h0; exact h0
    · have hb : ((m &&& 2) != 0) = true := hbit
      simp only [hb, ↓reduceIte] at h1; exact h1
    · have hb : ((m &&& 4) != 0) = true := hbit
      simp only [hb, ↓reduceIte] at h2; exact h2
    · have hb : ((m &&& 8) != 0) = true := hbit
      simp only [hb, ↓reduceIte] at h3; exact h3
  · intro q₁ q₂ _ _ heq
    rw [proj_eq_iff] at heq
    simp only [evalFlat_append]
    have h0 : evalFlat (if (m &&& 1) != 0 then b0 else []) (tuple5 X Y q₁) =
              evalFlat (if (m &&& 1) != 0 then b0 else []) (tuple5 X Y q₂) := by
      by_cases hb : (m &&& 1) != 0
      · simp only [hb, ↓reduceIte]; exact heq 0 ((mem_maskBits_iff m 0).mpr ⟨by decide, hb⟩)
      · simp only [hb]; rfl
    have h1 : evalFlat (if (m &&& 2) != 0 then b1 else []) (tuple5 X Y q₁) =
              evalFlat (if (m &&& 2) != 0 then b1 else []) (tuple5 X Y q₂) := by
      by_cases hb : (m &&& 2) != 0
      · simp only [hb, ↓reduceIte]; exact heq 1 ((mem_maskBits_iff m 1).mpr ⟨by decide, hb⟩)
      · simp only [hb]; rfl
    have h2 : evalFlat (if (m &&& 4) != 0 then b2 else []) (tuple5 X Y q₁) =
              evalFlat (if (m &&& 4) != 0 then b2 else []) (tuple5 X Y q₂) := by
      by_cases hb : (m &&& 4) != 0
      · simp only [hb, ↓reduceIte]; exact heq 2 ((mem_maskBits_iff m 2).mpr ⟨by decide, hb⟩)
      · simp only [hb]; rfl
    have h3 : evalFlat (if (m &&& 8) != 0 then b3 else []) (tuple5 X Y q₁) =
              evalFlat (if (m &&& 8) != 0 then b3 else []) (tuple5 X Y q₂) := by
      by_cases hb : (m &&& 8) != 0
      · simp only [hb, ↓reduceIte]; exact heq 3 ((mem_maskBits_iff m 3).mpr ⟨by decide, hb⟩)
      · simp only [hb]; rfl
    rw [h0, h1, h2, h3]

/-- Helper: applying a valid `c3b` row increases `evalOrbitArr` by a nonnegative amount
    minus the `BoundKind` contributions! -/
lemma applyRow_step
    (hdiff : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ → X ω₁ = X ω₂)
    (arr : List Int) (hlen : arr.length = orbitReps.length)
    (entry : Int × CertRow) (hvalid : checkRowValid true false entry = true) :
    (applyRow arr entry).length = orbitReps.length ∧
    evalOrbitArr μ₀ X Y (applyRow arr entry) ≥
      evalOrbitArr μ₀ X Y arr -
      (match entry.2 with
       | CertRow.bound BoundKind.A => (entry.1 : ℝ) * FinProb.H μ₀ X
       | CertRow.bound BoundKind.B => (entry.1 : ℝ) * FinProb.H μ₀ Y
       | CertRow.bound BoundKind.S => (entry.1 : ℝ) * FinProb.H μ₀ (fun ω => X ω + Y ω)
       | _ => 0) := by
  obtain ⟨w, row⟩ := entry
  have h5_ab : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q)) μ₀ (fun ω => (X ω, Y ω)) := fun p =>
    (FinProb.sameLaw_comp (μ₅_abcd_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1)) p).trans
      ((FinProb.sameLaw_comp (μ₂_abc_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1)) p).trans (μ₁_ab_sameLaw μ₀ X Y p))
  have h_raw1 : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat [⟨1, 0, 0, 0, 0, 0, 0⟩] (tuple5 X Y q)) = FinProb.H μ₀ X := by
    have h1 : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat [⟨1, 0, 0, 0, 0, 0, 0⟩] (tuple5 X Y q)) =
        FinProb.H (μ₅ μ₀ X Y) (a₅ X) :=
      FinProb.H_eq_of_supp_equiv _ _ _
        (fun q₁ q₂ _ _ h => by simpa [evalFlat, evalVec7, tuple5] using h)
        (fun q₁ q₂ _ _ h => by simp [evalFlat, evalVec7, tuple5, h])
    rw [h1]; exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp h5_ab Prod.fst)
  have h_raw2 : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat [⟨0, 1, 0, 0, 0, 0, 0⟩] (tuple5 X Y q)) = FinProb.H μ₀ Y := by
    have h1 : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat [⟨0, 1, 0, 0, 0, 0, 0⟩] (tuple5 X Y q)) =
        FinProb.H (μ₅ μ₀ X Y) (b₅ Y) :=
      FinProb.H_eq_of_supp_equiv _ _ _
        (fun q₁ q₂ _ _ h => by simpa [evalFlat, evalVec7, tuple5] using h)
        (fun q₁ q₂ _ _ h => by simp [evalFlat, evalVec7, tuple5, h])
    rw [h1]; exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp h5_ab Prod.snd)
  have h_raw3 : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat [⟨1, 1, 0, 0, 0, 0, 0⟩] (tuple5 X Y q)) =
      FinProb.H μ₀ (fun ω => X ω + Y ω) := by
    have h1 : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat [⟨1, 1, 0, 0, 0, 0, 0⟩] (tuple5 X Y q)) =
        FinProb.H (μ₅ μ₀ X Y) (fun q => a₅ X q + b₅ Y q) :=
      FinProb.H_eq_of_supp_equiv _ _ _
        (fun q₁ q₂ _ _ h => by simpa [evalFlat, evalVec7, tuple5] using h)
        (fun q₁ q₂ _ _ h => by simp [evalFlat, evalVec7, tuple5, h])
    rw [h1]; exact FinProb.H_eq_of_sameLaw (FinProb.sameLaw_comp h5_ab (fun p => p.1 + p.2))
  cases row with
  | ci idx rXZ rYZ rZ rXYZ =>
    simp only [checkRowValid, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨_, hci⟩
    cases hdef : ciDef idx with
    | none => rw [hdef] at hci; cases hci
    | some xyz =>
      obtain ⟨vx, vy, vz⟩ := xyz
      rw [hdef] at hci
      simp only [Bool.and_eq_true, beq_iff_eq] at hci
      rcases hci with ⟨⟨⟨hXZ, hYZ⟩, hZ⟩, hXYZ⟩
      unfold applyRow; dsimp only
      have s1 := evalOrbitArr_addOrbit μ₀ X Y arr rXZ w hlen hdiff _ hXZ
      have s2 := evalOrbitArr_addOrbit μ₀ X Y _ rYZ w s1.2 hdiff _ hYZ
      have s3 := evalOrbitArr_addOrbit μ₀ X Y _ rZ (-w) s2.2 hdiff _ hZ
      have s4 := evalOrbitArr_addOrbit μ₀ X Y _ rXYZ (-w) s3.2 hdiff _ hXYZ
      refine ⟨s4.2, ?_⟩
      rw [s4.1, s3.1, s2.1, s1.1]
      have h0 := ciDef_zero μ₀ X Y idx vx vy vz hdef
      have hw0 : (w : ℝ) * (FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vz) (tuple5 X Y q)) +
          FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vy ++ vz) (tuple5 X Y q)) -
          FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vz (tuple5 X Y q)) -
          FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vy ++ vz) (tuple5 X Y q))) = 0 := by
        rw [h0, mul_zero]
      push_cast; linarith
  | bound kind =>
    cases kind with
    | A =>
      unfold applyRow; dsimp only
      have hv1 : rawVecs 1 = some [⟨1, 0, 0, 0, 0, 0, 0⟩] := by decide
      have s1 := evalOrbitArr_addOrbit μ₀ X Y arr 1 (-w) hlen hdiff _ hv1
      refine ⟨s1.2, ?_⟩
      rw [s1.1, h_raw1]; push_cast; linarith
    | B =>
      unfold applyRow; dsimp only
      have hv2 : rawVecs 2 = some [⟨0, 1, 0, 0, 0, 0, 0⟩] := by decide
      have s1 := evalOrbitArr_addOrbit μ₀ X Y arr 2 (-w) hlen hdiff _ hv2
      refine ⟨s1.2, ?_⟩
      rw [s1.1, h_raw2]; push_cast; linarith
    | S =>
      unfold applyRow; dsimp only
      have hv3 : rawVecs 3 = some [⟨1, 1, 0, 0, 0, 0, 0⟩] := by decide
      have s1 := evalOrbitArr_addOrbit μ₀ X Y arr 3 (-w) hlen hdiff _ hv3
      refine ⟨s1.2, ?_⟩
      rw [s1.1, h_raw3]; push_cast; linarith
    | Du =>
      simp [checkRowValid] at hvalid
  | sub rX rY rZ rXZ rYZ rXYZ =>
    simp only [checkRowValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨hw_pos, hrest⟩
    cases hvX : rawVecs rX with | none => rw [hvX] at hrest; cases hrest | some vx =>
    cases hvY : rawVecs rY with | none => rw [hvX, hvY] at hrest; cases hrest | some vy =>
    cases hvZ : rawVecs rZ with | none => rw [hvX, hvY, hvZ] at hrest; cases hrest | some vz =>
    rw [hvX, hvY, hvZ] at hrest
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    rcases hrest with ⟨⟨⟨⟨hXZ, hYZ⟩, hXYZ⟩, _⟩, _⟩
    unfold applyRow; dsimp only
    have s1 := evalOrbitArr_addOrbit μ₀ X Y arr rXZ w hlen hdiff _ hXZ
    have s2 := evalOrbitArr_addOrbit μ₀ X Y _ rYZ w s1.2 hdiff _ hYZ
    have s3 := evalOrbitArr_addOrbit μ₀ X Y _ rZ (-w) s2.2 hdiff _ hvZ
    have s4 := evalOrbitArr_addOrbit μ₀ X Y _ rXYZ (-w) s3.2 hdiff _ hXYZ
    refine ⟨s4.2, ?_⟩
    rw [s4.1, s3.1, s2.1, s1.1, H_evalFlat_append, H_evalFlat_append, H_evalFlat_append3]
    have hsm := FinProb.H_submod (μ₅ μ₀ X Y) (fun q => evalFlat vx (tuple5 X Y q))
      (fun q => evalFlat vy (tuple5 X Y q)) (fun q => evalFlat vz (tuple5 X Y q))
    have hwr : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_of_lt hw_pos
    push_cast; nlinarith
  | mono rX rZ rXZ =>
    simp only [checkRowValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨hw_pos, hrest⟩
    cases hvX : rawVecs rX with | none => rw [hvX] at hrest; cases hrest | some vx =>
    cases hvZ : rawVecs rZ with | none => rw [hvX, hvZ] at hrest; cases hrest | some vz =>
    rw [hvX, hvZ] at hrest
    simp only [Bool.and_eq_true, beq_iff_eq] at hrest
    rcases hrest with ⟨hXZ, hcan⟩
    -- Notice: rawCanonId rXZ = rawCanonId rX implies rawOrbitId rXZ = rawOrbitId rX, hence H(rX) = H(rXZ) ≥ H(rZ)!
    unfold applyRow; dsimp only
    have s1 := evalOrbitArr_addOrbit μ₀ X Y arr rX w hlen hdiff _ hvX
    have s2 := evalOrbitArr_addOrbit μ₀ X Y _ rZ (-w) s1.2 hdiff _ hvZ
    refine ⟨s2.2, ?_⟩
    rw [s2.1, s1.1]
    have hXZ_eq_X : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vx (tuple5 X Y q)) =
        FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vz) (tuple5 X Y q)) := by
      -- Both have the same canonId -> same orbitId!
      have hoidX := evalOrbitArr_addOrbit μ₀ X Y arr rX 0 hlen hdiff _ hvX
      unfold rawCanonId at hcan
      unfold rawVecs at hvX hXZ
      cases hreX : listGet? rawFlats rX with | none => rw [hreX] at hvX; cases hvX | some reX =>
      cases hreXZ : listGet? rawFlats rXZ with | none => rw [hreXZ] at hXZ; cases hXZ | some reXZ =>
      rw [hreX, hreXZ] at hcan
      simp only [Option.some.injEq] at hcan
      cases hce : listGet? canonFlats reX.canonId with
      | none =>
        have hre_ok : checkRawEntry reX = true := rawFlats_all_valid rX reX hreX
        unfold checkRawEntry at hre_ok; rw [hce] at hre_ok; cases hre_ok
      | some ce =>
        have h1 := raw_H_eq_orbit μ₀ X Y hdiff rX ce.orbitId vx (by simp [rawVecs, hreX]; exact Option.some.inj (by simpa [hreX] using hvX)) (by simp [rawOrbitId, hreX, hce])
        have h2 := raw_H_eq_orbit μ₀ X Y hdiff rXZ ce.orbitId (vx ++ vz) (by simp [rawVecs, hreXZ]; exact Option.some.inj (by simpa [hreXZ] using hXZ)) (by simp [rawOrbitId, hreXZ, hcan, hce])
        exact h1.trans h2.symm
    have hle : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat vz (tuple5 X Y q)) ≤
        FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat (vx ++ vz) (tuple5 X Y q)) := by
      rw [H_evalFlat_append]
      exact FinProb.H_map_le (μ₅ μ₀ X Y) (fun q => (evalFlat vx (tuple5 X Y q), evalFlat vz (tuple5 X Y q))) Prod.snd
    have hwr : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_of_lt hw_pos
    rw [hXZ_eq_X]; push_cast; nlinarith
  | cutDfz1 subs15 =>
    simp only [checkRowValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨hw_pos, hsubs⟩
    rcases subs15_proj_eq μ₀ X Y subs15 hsubs with ⟨b0, b1, b2, b3, hsub⟩
    let V4 := pack4 (fun q => evalFlat b0 (tuple5 X Y q)) (fun q => evalFlat b1 (tuple5 X Y q))
                    (fun q => evalFlat b2 (tuple5 X Y q)) (fun q => evalFlat b3 (tuple5 X Y q))
    -- Fold over dfz1Target!
    have hfold : ∀ (kvs : List (Nat × Int)) (a0 : List Int),
        a0.length = orbitReps.length →
        (∀ kv ∈ kvs, 1 ≤ kv.1 ∧ kv.1 < 16) →
        let out := kvs.foldl (fun a (m, v) => match listGet? subs15 (m - 1) with | none => a | some rid => addOrbit a rid (w * v)) a0
        out.length = orbitReps.length ∧
        evalOrbitArr μ₀ X Y out = evalOrbitArr μ₀ X Y a0 + (w : ℝ) * evalMaskList (FinProb.H (μ₅ μ₀ X Y) ∘ proj V4) kvs := by
      intro kvs
      induction kvs with
      | nil => intro a0 hl _; exact ⟨hl, by simp [evalMaskList]⟩
      | cons kv rest ih =>
        obtain ⟨m, v⟩ := kv
        intro a0 hl hbounds
        have hm := hbounds (m, v) (List.mem_cons_self)
        rcases hsub m hm.1 hm.2 with ⟨rid, vs, hget, hrv, hH⟩
        simp only [List.foldl_cons, hget]
        have step1 := evalOrbitArr_addOrbit μ₀ X Y a0 rid (w * v) hl hdiff vs hrv
        have step2 := ih (addOrbit a0 rid (w * v)) step1.2 (fun x hx => hbounds x (List.mem_cons_of_mem _ hx))
        refine ⟨step2.1, ?_⟩
        rw [step2.2, step1.1, evalMaskList_cons, hH]
        simp only [Function.comp_apply]; push_cast; ring
    have hbounds : ∀ kv ∈ dfz1Target, 1 ≤ kv.1 ∧ kv.1 < 16 := by decide
    have hres := hfold dfz1Target arr hlen hbounds
    have hnn := dfz1_sound (μ₅ μ₀ X Y) (fun q => evalFlat b0 (tuple5 X Y q))
      (fun q => evalFlat b1 (tuple5 X Y q)) (fun q => evalFlat b2 (tuple5 X Y q)) (fun q => evalFlat b3 (tuple5 X Y q))
    have hwr : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_of_lt hw_pos
    dsimp only at hres
    refine ⟨hres.1, ?_⟩
    have heq : evalOrbitArr μ₀ X Y (applyRow arr (w, CertRow.cutDfz1 subs15)) =
        evalOrbitArr μ₀ X Y arr + (w : ℝ) * evalMaskList (FinProb.H (μ₅ μ₀ X Y) ∘ proj V4) dfz1Target := hres.2
    rw [heq]; nlinarith
  | cutDfz2 subs15 =>
    -- Not used in c3bRows (only DFZ1 and E_k), wait: check if DFZ2 is used in c3bRows!
    -- Even better: prove dfz2_sound too? Wait: let's check via evalScaledTerms_nonneg!
    simp only [checkRowValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨hw_pos, hsubs⟩
    rcases subs15_proj_eq μ₀ X Y subs15 hsubs with ⟨b0, b1, b2, b3, hsub⟩
    let V4 := pack4 (fun q => evalFlat b0 (tuple5 X Y q)) (fun q => evalFlat b1 (tuple5 X Y q))
                    (fun q => evalFlat b2 (tuple5 X Y q)) (fun q => evalFlat b3 (tuple5 X Y q))
    have hfold : ∀ (kvs : List (Nat × Int)) (a0 : List Int),
        a0.length = orbitReps.length →
        (∀ kv ∈ kvs, 1 ≤ kv.1 ∧ kv.1 < 16) →
        let out := kvs.foldl (fun a (m, v) => match listGet? subs15 (m - 1) with | none => a | some rid => addOrbit a rid (w * v)) a0
        out.length = orbitReps.length ∧
        evalOrbitArr μ₀ X Y out = evalOrbitArr μ₀ X Y a0 + (w : ℝ) * evalMaskList (FinProb.H (μ₅ μ₀ X Y) ∘ proj V4) kvs := by
      intro kvs
      induction kvs with
      | nil => intro a0 hl _; exact ⟨hl, by simp [evalMaskList]⟩
      | cons kv rest ih =>
        obtain ⟨m, v⟩ := kv
        intro a0 hl hbounds
        have hm := hbounds (m, v) (List.mem_cons_self)
        rcases hsub m hm.1 hm.2 with ⟨rid, vs, hget, hrv, hH⟩
        simp only [List.foldl_cons, hget]
        have step1 := evalOrbitArr_addOrbit μ₀ X Y a0 rid (w * v) hl hdiff vs hrv
        have step2 := ih (addOrbit a0 rid (w * v)) step1.2 (fun x hx => hbounds x (List.mem_cons_of_mem _ hx))
        refine ⟨step2.1, ?_⟩
        rw [step2.2, step1.1, evalMaskList_cons, hH]
        simp only [Function.comp_apply]; push_cast; ring
    have hbounds : ∀ kv ∈ dfz2Target, 1 ≤ kv.1 ∧ kv.1 < 16 := by decide
    have hres := hfold dfz2Target arr hlen hbounds
    have hnn : 0 ≤ evalMaskList (FinProb.H (μ₅ μ₀ X Y) ∘ proj V4) dfz2Target :=
      evalScaledTerms_nonneg (μ₅ μ₀ X Y) V4 dfzRecipe dfz2ProofTerms 2 dfz2Target
        (Or.inl rfl) (by decide) (by decide) dfz2_copy_proof_valid
    have hwr : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_of_lt hw_pos
    dsimp only at hres
    refine ⟨hres.1, ?_⟩
    have heq : evalOrbitArr μ₀ X Y (applyRow arr (w, CertRow.cutDfz2 subs15)) =
        evalOrbitArr μ₀ X Y arr + (w : ℝ) * evalMaskList (FinProb.H (μ₅ μ₀ X Y) ∘ proj V4) dfz2Target := hres.2
    rw [heq]; nlinarith
  | cutEk k subs15 =>
    simp only [checkRowValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨⟨hw_pos, hk3⟩, hsubs⟩
    rcases subs15_proj_eq μ₀ X Y subs15 hsubs with ⟨b0, b1, b2, b3, hsub⟩
    let V4 := pack4 (fun q => evalFlat b0 (tuple5 X Y q)) (fun q => evalFlat b1 (tuple5 X Y q))
                    (fun q => evalFlat b2 (tuple5 X Y q)) (fun q => evalFlat b3 (tuple5 X Y q))
    have hfold : ∀ (kvs : List (Nat × Int)) (a0 : List Int),
        a0.length = orbitReps.length →
        (∀ kv ∈ kvs, 1 ≤ kv.1 ∧ kv.1 < 16) →
        let out := kvs.foldl (fun a (m, v) => match listGet? subs15 (m - 1) with | none => a | some rid => addOrbit a rid (w * v)) a0
        out.length = orbitReps.length ∧
        evalOrbitArr μ₀ X Y out = evalOrbitArr μ₀ X Y a0 + (w : ℝ) * evalMaskList (FinProb.H (μ₅ μ₀ X Y) ∘ proj V4) kvs := by
      intro kvs
      induction kvs with
      | nil => intro a0 hl _; exact ⟨hl, by simp [evalMaskList]⟩
      | cons kv rest ih =>
        obtain ⟨m, v⟩ := kv
        intro a0 hl hbounds
        have hm := hbounds (m, v) (List.mem_cons_self)
        rcases hsub m hm.1 hm.2 with ⟨rid, vs, hget, hrv, hH⟩
        simp only [List.foldl_cons, hget]
        have step1 := evalOrbitArr_addOrbit μ₀ X Y a0 rid (w * v) hl hdiff vs hrv
        have step2 := ih (addOrbit a0 rid (w * v)) step1.2 (fun x hx => hbounds x (List.mem_cons_of_mem _ hx))
        refine ⟨step2.1, ?_⟩
        rw [step2.2, step1.1, evalMaskList_cons, hH]
        simp only [Function.comp_apply]; push_cast; ring
    have hbounds : ∀ kv ∈ ekCutList k, 1 ≤ kv.1 ∧ kv.1 < 16 := by
      -- addMaskInt skips m == 0 and every mask in cmiTerms of 1,2,4,8 is < 16!
      have hadd : ∀ (m0 : Nat) (v0 : Int) (acc : List (Nat × Int)), m0 < 16 →
          (∀ x ∈ acc, 1 ≤ x.1 ∧ x.1 < 16) → ∀ x ∈ addMaskInt m0 v0 acc, 1 ≤ x.1 ∧ x.1 < 16 := by
        intro m0 v0 acc hm0 hacc
        unfold addMaskInt
        by_cases h0 : (m0 == 0 || v0 == 0) = true
        · simp only [h0, ↓reduceIte]; exact hacc
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          have hm1 : 1 ≤ m0 := by
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0; omega
          induction acc with
          | nil => intro x hx; simp [addMaskInt.go] at hx; rw [hx]; exact ⟨hm1, hm0⟩
          | cons kv rest ihr =>
            intro x hx
            simp only [addMaskInt.go] at hx
            split_ifs at hx
            · exact hacc x (List.mem_cons_of_mem _ hx)
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hacc kv (List.mem_cons_self)
              · exact hacc x (List.mem_cons_of_mem _ hx')
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hm1, hm0⟩
              · exact hacc x hx'
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact hacc kv (List.mem_cons_self)
              · exact ihr (fun y hy => hacc y (List.mem_cons_of_mem _ hy)) x hx'
      have hfold_b : ∀ (a b c : Nat) (s : Int) (acc : List (Nat × Int)),
          a < 16 → b < 16 → c < 16 → (∀ x ∈ acc, 1 ≤ x.1 ∧ x.1 < 16) →
          ∀ x ∈ (cmiTerms a b c).foldl (fun st (mm, sg) => addMaskInt mm (s * sg) st) acc, 1 ≤ x.1 ∧ x.1 < 16 := by
        intro a b c s acc ha hb hc hacc
        have hor : ∀ u < 16, ∀ v < 16, (u ||| v) < 16 := by decide
        simp only [cmiTerms, List.foldl_cons, List.foldl_nil]
        exact hadd _ _ _ (hor _ (hor _ ha _ hb) _ hc)
          (hadd _ _ _ hc (hadd _ _ _ (hor _ hb _ hc) (hadd _ _ _ (hor _ ha _ hc) hacc)))
      unfold ekCutList; dsimp only
      exact hfold_b 4 8 0 _ _ (by decide) (by decide) (by decide)
        (hfold_b 1 2 8 _ _ (by decide) (by decide) (by decide)
        (hfold_b 2 4 1 _ _ (by decide) (by decide) (by decide)
        (hfold_b 1 4 2 _ _ (by decide) (by decide) (by decide)
        (hfold_b 1 2 4 _ _ (by decide) (by decide) (by decide)
        (hfold_b 1 2 0 _ _ (by decide) (by decide) (by decide) (fun _ h => nomatch h))))))
    have hres := hfold (ekCutList k) arr hlen hbounds
    have hnn := matus_Ek_sound k hk3 (μ₅ μ₀ X Y) (fun q => evalFlat b0 (tuple5 X Y q))
      (fun q => evalFlat b1 (tuple5 X Y q)) (fun q => evalFlat b2 (tuple5 X Y q)) (fun q => evalFlat b3 (tuple5 X Y q))
    have hwr : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast le_of_lt hw_pos
    dsimp only at hres
    refine ⟨hres.1, ?_⟩
    have heq : evalOrbitArr μ₀ X Y (applyRow arr (w, CertRow.cutEk k subs15)) =
        evalOrbitArr μ₀ X Y arr + (w : ℝ) * evalMaskList (FinProb.H (μ₅ μ₀ X Y) ∘ proj V4) (ekCutList k) := hres.2
    rw [heq]; nlinarith

/-- Unsymmetrized entropy inequality from `c3bRows` for ANY difference-injective `(X, Y)` in ANY `AddCommGroup G`! -/
theorem c3b_entropy_unsym
    (hdiff : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ → X ω₁ = X ω₂) :
    (c3bD : ℝ) * FinProb.H μ₀ (fun ω => X ω - Y ω) ≤
      (boundSum c3bRows BoundKind.A : ℝ) * FinProb.H μ₀ X +
      (boundSum c3bRows BoundKind.B : ℝ) * FinProb.H μ₀ Y +
      (boundSum c3bRows BoundKind.S : ℝ) * FinProb.H μ₀ (fun ω => X ω + Y ω) := by
  -- 1. Evaluate `evalOrbitArr c3bResiduals = 0` because orbit 0 is `[]` (entropy 0) and orbits ≥ 1 are all 0!
  have hres_zero : evalOrbitArr μ₀ X Y c3bResiduals = 0 := by
    have hrep0 : listGet? orbitReps 0 = some [] := by
      have h := c3b_empty_residual; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
    have hH0 : hOrbit μ₀ X Y 0 = 0 := by
      unfold hOrbit; rw [hrep0]; dsimp only
      have hconst : (fun q : Ω₅ Ω₀ => evalFlat [] (tuple5 X Y q)) = fun _ => ([] : List G) := rfl
      rw [hconst]; exact FinProb.H_const _ []
    have hall0 := c3b_zero_residuals_nonempty
    unfold evalOrbitArr
    have hall_gen : ∀ (xs : List Int), allZeroFrom1 xs = true → ∀ (i' : Nat), ((listGet? xs (i' + 1)).getD 0 : ℝ) = 0 := by
      intro xs hxs i'
      cases xs with
      | nil => simp [listGet?]
      | cons hd tl =>
        simp only [allZeroFrom1, List.all_eq_true, beq_iff_eq] at hxs
        simp only [listGet?]
        cases hg : listGet? tl i' with
        | none => simp
        | some v =>
          have hv0 : v = 0 := hxs v (listGet_mem tl i' v hg)
          simp [hv0]
    have hterm_zero : ∀ i, ((listGet? c3bResiduals i).getD 0 : ℝ) * hOrbit μ₀ X Y i = 0 := by
      intro i
      cases i with
      | zero => rw [hH0, mul_zero]
      | succ i' => rw [hall_gen c3bResiduals hall0 i', zero_mul]
    have hfold0 : ∀ (l : List Nat), l.foldl (fun acc i => acc + ((listGet? c3bResiduals i).getD 0 : ℝ) * hOrbit μ₀ X Y i) 0 = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.foldl_cons, zero_add, hterm_zero x]; exact ih
    exact hfold0 (List.range c3bResiduals.length)
  -- 2. Evaluate `evalOrbitArr` across `c3bRows.foldl applyRow init` and `addOrbit _ 4 c3bD`!
  have hvalid_all : c3bRows.all (checkRowValid true false) = true := by
    have h := c3b_rows_signs_ci_bounds_valid
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1
  have hfold_rows : ∀ (rows : List (Int × CertRow)) (arr : List Int),
      arr.length = orbitReps.length →
      rows.all (checkRowValid true false) = true →
      let out := rows.foldl applyRow arr
      out.length = orbitReps.length ∧
      evalOrbitArr μ₀ X Y out ≥
        evalOrbitArr μ₀ X Y arr -
        ((boundSum rows BoundKind.A : ℝ) * FinProb.H μ₀ X +
         (boundSum rows BoundKind.B : ℝ) * FinProb.H μ₀ Y +
         (boundSum rows BoundKind.S : ℝ) * FinProb.H μ₀ (fun ω => X ω + Y ω)) := by
    intro rows
    induction rows with
    | nil =>
      intro arr hl _
      refine ⟨hl, ?_⟩
      simp [boundSum]
    | cons entry rest ih =>
      intro arr hl hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hst := applyRow_step μ₀ X Y hdiff arr hl entry hall.1
      have hrest := ih (applyRow arr entry) hst.1 hall.2
      -- Relate boundSum (entry :: rest) k to boundSum rest k!
      have hbs : ∀ k : BoundKind, boundSum (entry :: rest) k =
          (match entry.2 with | CertRow.bound bk => if bk == k then entry.1 else 0 | _ => 0) + boundSum rest k := by
        intro k
        unfold boundSum
        simp only [List.foldl_cons, zero_add]
        have hshift : ∀ (l : List (Int × CertRow)) (init : Int),
            l.foldl (fun acc x => match x.2 with | CertRow.bound bk => if bk == k then acc + x.1 else acc | _ => acc) init =
            init + l.foldl (fun acc x => match x.2 with | CertRow.bound bk => if bk == k then acc + x.1 else acc | _ => acc) 0 := by
          intro l; induction l with
          | nil => intro init; simp
          | cons p ps ih2 =>
            intro init
            simp only [List.foldl_cons, zero_add]
            cases p.2 with
            | bound bk =>
              by_cases hbk : bk == k
              · simp only [hbk, ↓reduceIte]; rw [ih2 (init + p.1), ih2 p.1]; omega
              · simp only [hbk, Bool.false_eq_true, ↓reduceIte]; exact ih2 init
            | _ => exact ih2 init
        cases entry.2 with
        | bound bk =>
          by_cases hbk : bk == k
          · simp only [hbk, ↓reduceIte]; exact hshift rest entry.1
          · simp only [hbk, Bool.false_eq_true, ↓reduceIte, zero_add]
        | _ => simp
      refine ⟨hrest.1, ?_⟩
      dsimp only at hrest ⊢
      rw [List.foldl_cons, hbs BoundKind.A, hbs BoundKind.B, hbs BoundKind.S]
      have hge1 := hst.2
      have hge2 := hrest.2
      cases hrow : entry.2 with
      | bound bk =>
        rw [hrow] at hge1
        cases bk <;> simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq] at hge1 ⊢ <;> push_cast <;> linarith
      | _ =>
        rw [hrow] at hge1
        simp only at hge1 ⊢; push_cast; linarith
  -- Apply hfold_rows to init = listReplicateInt orbitReps.length 0!
  have hinit_len : (listReplicateInt orbitReps.length 0).length = orbitReps.length := by
    have : ∀ n, (listReplicateInt n 0).length = n := by
      intro n; induction n with | zero => rfl | succ m ih => simp [listReplicateInt, ih]
    exact this orbitReps.length
  have hinit_eval : evalOrbitArr μ₀ X Y (listReplicateInt orbitReps.length 0) = 0 := by
    have hget0 : ∀ n i, (listGet? (listReplicateInt n 0) i).getD 0 = 0 := by
      intro n; induction n with
      | zero => intro i; simp [listReplicateInt, listGet?]
      | succ m ih =>
        intro i; cases i with
        | zero => simp [listReplicateInt, listGet?]
        | succ i' => exact ih i'
    unfold evalOrbitArr
    have hfold0 : ∀ (l : List Nat),
        l.foldl (fun acc i => acc + ((listGet? (listReplicateInt orbitReps.length 0) i).getD 0 : ℝ) * hOrbit μ₀ X Y i) 0 = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => rw [List.foldl_cons, zero_add, hget0, Int.cast_zero, zero_mul]; exact ih
    exact hfold0 _
  have hrows := hfold_rows c3bRows (listReplicateInt orbitReps.length 0) hinit_len hvalid_all
  have hv4 : rawVecs 4 = some [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩] := by decide
  have hadd4 := evalOrbitArr_addOrbit μ₀ X Y (c3bRows.foldl applyRow (listReplicateInt orbitReps.length 0))
    4 c3bD hrows.1 hdiff _ hv4
  -- Show H(rawVecs 4) = H(X - Y)!
  have hH4 : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩] (tuple5 X Y q)) =
      FinProb.H μ₀ (fun ω => X ω - Y ω) := by
    have h5_ab : FinProb.SameLaw (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q)) μ₀ (fun ω => (X ω, Y ω)) := fun p =>
      (FinProb.sameLaw_comp (μ₅_abcd_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1)) p).trans
        ((FinProb.sameLaw_comp (μ₂_abc_sameLaw μ₀ X Y) (fun u => (u.1, u.2.1)) p).trans (μ₁_ab_sameLaw μ₀ X Y p))
    have h1 : FinProb.H (μ₅ μ₀ X Y) (fun q => evalFlat [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩] (tuple5 X Y q)) =
        FinProb.H (μ₅ μ₀ X Y) (fun q => (a₅ X q, b₅ Y q)) :=
      FinProb.H_eq_of_supp_equiv _ _ _
        (fun q₁ q₂ _ _ h => by simpa [evalFlat, evalVec7, tuple5] using h)
        (fun q₁ q₂ _ _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [evalFlat, evalVec7, tuple5, h1, h2])
    rw [h1, FinProb.H_eq_of_sameLaw h5_ab]
    refine FinProb.H_eq_of_supp_equiv μ₀ _ _ ?_ ?_
    · intro ω₁ ω₂ _ _ h; rcases Prod.mk.inj h with ⟨hx, hy⟩; rw [hx, hy]
    · intro ω₁ ω₂ h1 h2 hd
      have hx := hdiff ω₁ ω₂ h1 h2 hd
      have hy : Y ω₁ = Y ω₂ := by rw [hx] at hd; exact sub_right_inj.mp hd
      exact Prod.ext hx hy
  have hres_eq : evalOrbitArr μ₀ X Y c3bResiduals =
      evalOrbitArr μ₀ X Y (c3bRows.foldl applyRow (listReplicateInt orbitReps.length 0)) +
      (c3bD : ℝ) * FinProb.H μ₀ (fun ω => X ω - Y ω) := by
    change evalOrbitArr μ₀ X Y (addOrbit (c3bRows.foldl applyRow (listReplicateInt orbitReps.length 0)) 4 c3bD) = _
    rw [hadd4.1, hH4]
  linarith [hrows.2]

end Tower

/-! ## Symmetrized All-Abelian-Groups Entropy Theorem -/

/-- Exact symmetrized weighted entropy inequality for ANY difference-injective `(X, Y)`
    in ANY `AddCommGroup G` (zero torsion assumptions!):
    `14603869870143 * H(X - Y) ≤ 10025575483564 * (H(X) + H(Y)) + 6540859482080 * H(X + Y)`. -/
theorem c3b_entropy_all_groups {G Ω₀ : Type*} [AddCommGroup G] [Fintype Ω₀]
    (μ₀ : FinProb Ω₀) (X Y : Ω₀ → G)
    (hdiff : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → X ω₁ - Y ω₁ = X ω₂ - Y ω₂ → X ω₁ = X ω₂) :
    (14603869870143 : ℝ) * FinProb.H μ₀ (fun ω => X ω - Y ω) ≤
      (10025575483564 : ℝ) * (FinProb.H μ₀ X + FinProb.H μ₀ Y) +
      (6540859482080 : ℝ) * FinProb.H μ₀ (fun ω => X ω + Y ω) := by
  have h1 := c3b_entropy_unsym μ₀ X Y hdiff
  have hdiff_swap : ∀ ω₁ ω₂, 0 < μ₀.p ω₁ → 0 < μ₀.p ω₂ → Y ω₁ - X ω₁ = Y ω₂ - X ω₂ → Y ω₁ = Y ω₂ := by
    intro ω₁ ω₂ hp1 hp2 hd
    have hd' : X ω₁ - Y ω₁ = X ω₂ - Y ω₂ := by
      have := congrArg Neg.neg hd
      simpa [neg_sub] using this
    have hx := hdiff ω₁ ω₂ hp1 hp2 hd'
    rw [hx] at hd'; exact sub_right_inj.mp hd'
  have h2 := c3b_entropy_unsym μ₀ Y X hdiff_swap
  have hH_neg : FinProb.H μ₀ (fun ω => Y ω - X ω) = FinProb.H μ₀ (fun ω => X ω - Y ω) :=
    FinProb.H_eq_of_supp_equiv μ₀ _ _
      (fun ω₁ ω₂ _ _ h => by have := congrArg Neg.neg h; simpa [neg_sub] using this)
      (fun ω₁ ω₂ _ _ h => by have := congrArg Neg.neg h; simpa [neg_sub] using this)
  have hH_comm : FinProb.H μ₀ (fun ω => Y ω + X ω) = FinProb.H μ₀ (fun ω => X ω + Y ω) := by
    have : (fun ω => Y ω + X ω) = (fun ω => X ω + Y ω) := by funext ω; exact add_comm _ _
    rw [this]
  rw [hH_neg, hH_comm] at h2
  have hsym := c3b_symmetrization_exact
  simp only [Bool.and_eq_true, beq_iff_eq] at hsym
  rcases hsym with ⟨⟨⟨hD, hAB⟩, hS⟩, _⟩
  have hDr : (2 : ℝ) * (c3bD : ℝ) = (112 : ℝ) * 14603869870143 := by exact_mod_cast hD
  have hABr : (boundSum c3bRows BoundKind.A : ℝ) + (boundSum c3bRows BoundKind.B : ℝ) =
      (112 : ℝ) * 10025575483564 := by exact_mod_cast hAB
  have hSr : (2 : ℝ) * (boundSum c3bRows BoundKind.S : ℝ) = (112 : ℝ) * 6540859482080 := by exact_mod_cast hS
  have hsum : ((2 : ℝ) * (c3bD : ℝ)) * FinProb.H μ₀ (fun ω => X ω - Y ω) ≤
      ((boundSum c3bRows BoundKind.A : ℝ) + (boundSum c3bRows BoundKind.B : ℝ)) *
        (FinProb.H μ₀ X + FinProb.H μ₀ Y) +
      ((2 : ℝ) * (boundSum c3bRows BoundKind.S : ℝ)) * FinProb.H μ₀ (fun ω => X ω + Y ω) := by
    linarith
  rw [hDr, hABr, hSr] at hsum
  linarith

end C3bPalomar
