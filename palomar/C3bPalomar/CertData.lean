module

@[expose] public section

/-!
# Standalone Lean 4 Certificate Checker for Q7D Copy-Lemma Bounds (`DFZ1`, `DFZ2`, `E_k`)

`Init`-only Lean 4.37.1 formalization (zero Mathlib, zero `sorry`, zero `native_decide`,
standard Lean core axioms only) verifying the finite algebraic and combinatorial certificate
identities behind two rational upper bounds:
1. All-abelian-groups $C_{3b} \le 618418847656 / 339624880701$, strictly beating Pantano (`229318770171013 / 125937880980544`).
2. Cubic parity-section energy bound $\log_2 E_3(S_f)/n \le 365515059065768 / 105458214578779$, strictly beating `Du + Pantano raw` (`2583644635481647 / 745430803455218`).

**Formalization scope:** This file verifies inside the Lean 4 kernel: (i) the Copy-Lemma
derivations of `DFZ1`, `DFZ2`, `E_3`, and the symbolic quadratic inductive step `E_k - E_{k-1}`
together with algebraic positivity `quad_pos_of_nonneg` for all `k >= 4`; (ii) unimodularity and
vertex preservation of the five guarded Q7D symmetries; (iii) explicit $\mathbb{Z}$-span and
difference-injectivity closure witnesses for all `366` raw flats (with table-length guard) and
guarded symmetry paths for all `173` canonical flats across `74` orbit representatives; and
(iv) row positivity, CI inventory, allowed-bound enforcement, zero non-empty residuals,
symmetrization, and strict rational comparisons. The semantic reduction from arbitrary finite
abelian groups to the Q7D Shannon/Copy-Lemma entropy model, distributional symmetry invariance,
and Du's cardinality/entropy inequality remain outside this `Init`-only Lean kernel.
-/

namespace C3bPalomar

set_option maxRecDepth 20000

def listGet? : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

def listAddAt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | x :: xs, 0, d => (x + d) :: xs
  | x :: xs, n + 1, d => x :: listAddAt xs n d

def listReplicateInt : Nat → Int → List Int
  | 0, _ => []
  | n + 1, v => v :: listReplicateInt n v

/-- 7-dimensional integer linear form over `(a, b, c, d, t, w, z)`. -/
structure Vec7 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int
  v5 : Int
  v6 : Int
  deriving Repr, DecidableEq

def vecZero : Vec7 := ⟨0, 0, 0, 0, 0, 0, 0⟩

def vecAdd (x y : Vec7) : Vec7 :=
  ⟨x.v0 + y.v0, x.v1 + y.v1, x.v2 + y.v2, x.v3 + y.v3, x.v4 + y.v4, x.v5 + y.v5, x.v6 + y.v6⟩

def vecSub (x y : Vec7) : Vec7 :=
  ⟨x.v0 - y.v0, x.v1 - y.v1, x.v2 - y.v2, x.v3 - y.v3, x.v4 - y.v4, x.v5 - y.v5, x.v6 - y.v6⟩

def vecNeg (x : Vec7) : Vec7 :=
  ⟨-x.v0, -x.v1, -x.v2, -x.v3, -x.v4, -x.v5, -x.v6⟩

def vecScale (c : Int) (x : Vec7) : Vec7 :=
  ⟨c * x.v0, c * x.v1, c * x.v2, c * x.v3, c * x.v4, c * x.v5, c * x.v6⟩

def linComb : List Int → List Vec7 → Vec7
  | [], _ => vecZero
  | _, [] => vecZero
  | c :: cs, v :: vs => vecAdd (vecScale c v) (linComb cs vs)

def checkMatEq (M : List (List Int)) (basis target : List Vec7) : Bool :=
  M.length == target.length &&
  (M.zip target).all (fun (row, tgt) => row.length == basis.length && linComb row basis == tgt)

/-- 13 difference-injective vertex pairs `(x, y)` on Q7D. -/
def vertices : List (Vec7 × Vec7) := [
  (⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩),
  (⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩),
  (⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩),
  (⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩),
  (⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, -1, 0, 0⟩),
  (⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩),
  (⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, -1, 0, 0⟩),
  (⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, -1, 0⟩),
  (⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩),
  (⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 1, 0, 0, -1, 0⟩),
  (⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, -1⟩),
  (⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 1, 0, 0, -1, 0, 0⟩),
  (⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 1, 0, 0, 0, -1⟩)
]

/-- Five guarded Q7D involutive symmetries (each unimodular over Z on its guarded subspace). -/
def symGuardVec (idx : Nat) (r : Vec7) : Bool :=
  match idx with
  | 0 => true
  | 1 => r.v6 == 0
  | 2 => r.v4 == 0 && r.v6 == 0
  | 3 => r.v4 == 0 && r.v5 == 0 && r.v6 == 0
  | 4 => r.v4 == 0 && r.v5 == 0 && r.v6 == 0
  | _ => false

def symGuardFlat (idx : Nat) (f : List Vec7) : Bool :=
  f.all (symGuardVec idx)

def applySym (idx : Nat) (r : Vec7) : Vec7 :=
  match idx with
  | 0 => ⟨r.v0, r.v1, r.v2, r.v3, r.v0 - r.v1 - r.v4, r.v6, r.v5⟩
  | 1 => ⟨r.v3, r.v2, r.v1, r.v0, r.v5, r.v4, 0⟩
  | 2 => ⟨r.v0, r.v1, r.v2, r.v3, 0, r.v3 - r.v2 - r.v5, 0⟩
  | 3 => ⟨r.v3, r.v1, r.v2, r.v0, 0, 0, 0⟩
  | 4 => ⟨r.v0, r.v2, r.v1, r.v3, 0, 0, 0⟩
  | _ => r

def basis7 : List Vec7 := [
  ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 1⟩
]

def checkSymInvolution (idx : Nat) : Bool :=
  basis7.all (fun e => !symGuardVec idx e || (symGuardVec idx (applySym idx e) && applySym idx (applySym idx e) == e))

theorem q7d_symmetries_involutions_and_unimodular :
    ([0, 1, 2, 3, 4].all checkSymInvolution) = true := by
  decide

def isVertexPair (p : Vec7 × Vec7) : Bool :=
  let (x, y) := p
  vertices.any (fun (a, b) => (x == a && y == b) || (x == b && y == a) || (x == vecNeg a && y == vecNeg b) || (x == vecNeg b && y == vecNeg a))

def checkSymVertices (idx : Nat) : Bool :=
  vertices.all (fun (x, y) =>
    !(symGuardVec idx x && symGuardVec idx y) ||
    isVertexPair (applySym idx x, applySym idx y))

theorem q7d_symmetries_preserve_domain_vertices :
    ([0, 1, 2, 3, 4].all checkSymVertices) = true := by
  decide

/-! ## Copy-Lemma Proof Engine (`DFZ1`, `DFZ2`, `E_3`, symbolic `E_k`) -/

inductive CopyAtom where
  | ci (step : Nat)
  | copyEq (step : Nat) (t : Nat) (p : Nat)
  | mono (x : Nat)
  | submod (x y z : Nat)
  deriving BEq, Repr

def isPow2 (x : Nat) : Bool :=
  x > 0 && (x &&& (x - 1)) == 0

def bitLen (n : Nat) : Nat :=
  if n == 0 then 0
  else if n < 2 then 1
  else if n < 4 then 2
  else if n < 8 then 3
  else if n < 16 then 4
  else if n < 32 then 5
  else if n < 64 then 6
  else if n < 128 then 7
  else if n < 256 then 8
  else 9

def stepInfo (recipe : List (List Nat × Nat)) : List (Nat × Nat × Nat × List Nat) × Nat :=
  let rec go (old : Nat) (rem : List (List Nat × Nat)) (acc : List (Nat × Nat × Nat × List Nat)) :
      List (Nat × Nat × Nat × List Nat) × Nat :=
    match rem with
    | [] => (acc.reverse, old)
    | (srcs, z) :: rest =>
      let fresh := (((1 <<< srcs.length) - 1) <<< bitLen old)
      go (old ||| fresh) rest ((fresh, old, z, srcs) :: acc)
  go 15 recipe []

def origOf (fresh t : Nat) (srcs : List Nat) : Nat :=
  let rec go (pos : Nat) (rem : List Nat) (acc : Nat) : Nat :=
    match rem with
    | [] => acc
    | src :: rest =>
      let bit := 1 <<< pos
      let acc' := if (t &&& bit) != 0 then (acc ||| src) else acc
      go (pos + 1) rest acc'
  let startPos := bitLen fresh - srcs.length
  go startPos srcs 0

def cmiTerms (x y z : Nat) : List (Nat × Int) :=
  [(x ||| z, 1), (y ||| z, 1), (z, -1), (x ||| y ||| z, -1)]

def evalCopyAtom (steps : List (Nat × Nat × Nat × List Nat)) (allMask : Nat) (a : CopyAtom) :
    Option (Bool × List (Nat × Int)) :=
  match a with
  | CopyAtom.ci s =>
    match listGet? steps s with
    | none => none
    | some (fresh, old, z, _) => some (false, cmiTerms fresh old z)
  | CopyAtom.copyEq s t p =>
    match listGet? steps s with
    | none => none
    | some (fresh, _, z, srcs) =>
      if t > 0 && (t &&& fresh) == t && (p &&& z) == p then
        let orig := origOf fresh t srcs
        some (false, [(t ||| p, 1), (orig ||| p, -1)])
      else none
  | CopyAtom.mono x =>
    if isPow2 x && (x &&& allMask) == x then
      some (true, [(allMask, 1), (allMask ^^^ x, -1)])
    else none
  | CopyAtom.submod x y z =>
    if isPow2 x && isPow2 y && x != y && (x &&& allMask) == x && (y &&& allMask) == y &&
       (z &&& (allMask ^^^ x ^^^ y)) == z then
      some (true, cmiTerms x y z)
    else none

def addMaskInt (m : Nat) (v : Int) (acc : List (Nat × Int)) : List (Nat × Int) :=
  if m == 0 || v == 0 then acc
  else
    let rec go : List (Nat × Int) → List (Nat × Int)
      | [] => [(m, v)]
      | (k, cur) :: rest =>
        if k == m then
          let nv := cur + v
          if nv == 0 then rest else (k, nv) :: rest
        else if m < k then
          (m, v) :: (k, cur) :: rest
        else
          (k, cur) :: go rest
    go acc

def evalScaledTerms (recipe : List (List Nat × Nat)) (terms : List (CopyAtom × Int)) :
    Option (List (Nat × Int)) :=
  let (steps, allMask) := stepInfo recipe
  let rec go (rem : List (CopyAtom × Int)) (acc : List (Nat × Int)) : Option (List (Nat × Int)) :=
    match rem with
    | [] => some acc
    | (atom, w) :: rest =>
      match evalCopyAtom steps allMask atom with
      | none => none
      | some (isIneq, kvs) =>
        if w == 0 || (isIneq && w <= 0) then none
        else
          let acc' := kvs.foldl (fun a (m, c) => addMaskInt m (w * c) a) acc
          go rest acc'
  go terms []

def normalizeTarget (scale : Int) (kvs : List (Nat × Int)) : List (Nat × Int) :=
  kvs.foldl (fun a (m, c) => addMaskInt m (scale * c) a) []

def dfzRecipe : List (List Nat × Nat) := [([1, 8], 6), ([2], 21)]
def e3Recipe : List (List Nat × Nat) := [([1, 8], 6), ([2], 21), ([64], 19)]
def ekStepRecipe : List (List Nat × Nat) := [([1], 6)]

def dfz1Target : List (Nat × Int) := [(1, (-3)), (2, (-5)), (3, 6), (4, (-2)), (5, 5), (6, 7), (7, (-8)), (9, 2), (10, 2), (11, (-2)), (12, (-2))]
def dfz2Target : List (Nat × Int) := [(1, (-3)), (2, (-3)), (3, 6), (4, (-4)), (5, 5), (6, 7), (7, (-8)), (9, 2), (10, (-2)), (12, 2), (13, (-2))]
def e3Target : List (Nat × Int) := [(1, (-4)), (2, (-8)), (3, 9), (4, (-5)), (5, 9), (6, 13), (7, (-14)), (9, 3), (10, 3), (11, (-3)), (12, (-3))]
def dfz1ProofTerms : List (CopyAtom × Int) := [
  (CopyAtom.ci 0, (-12)),
  (CopyAtom.copyEq 0 48 2, 1),
  (CopyAtom.copyEq 0 48 0, (-1)),
  (CopyAtom.copyEq 0 32 4, 1),
  (CopyAtom.copyEq 0 32 2, (-1)),
  (CopyAtom.copyEq 0 16 6, 10),
  (CopyAtom.copyEq 0 16 4, (-6)),
  (CopyAtom.copyEq 0 16 2, (-7)),
  (CopyAtom.copyEq 0 16 0, 3),
  (CopyAtom.ci 1, (-4)),
  (CopyAtom.copyEq 1 64 21, 4),
  (CopyAtom.copyEq 1 64 17, 2),
  (CopyAtom.copyEq 1 64 16, (-5)),
  (CopyAtom.copyEq 1 64 4, (-2)),
  (CopyAtom.copyEq 1 64 1, (-5)),
  (CopyAtom.copyEq 1 64 0, 6),
  (CopyAtom.submod 1 2 72, 1),
  (CopyAtom.submod 1 2 24, 2),
  (CopyAtom.submod 1 4 66, 1),
  (CopyAtom.submod 1 4 50, 1),
  (CopyAtom.submod 1 16 98, 1),
  (CopyAtom.submod 1 16 64, 4),
  (CopyAtom.submod 1 16 46, 2),
  (CopyAtom.submod 1 16 38, 1),
  (CopyAtom.submod 1 16 4, 4),
  (CopyAtom.submod 1 32 30, 8),
  (CopyAtom.submod 1 32 14, 3),
  (CopyAtom.submod 1 32 2, 1),
  (CopyAtom.submod 1 64 46, 1),
  (CopyAtom.submod 2 16 96, 1),
  (CopyAtom.submod 2 16 12, 2),
  (CopyAtom.submod 2 64 36, 1),
  (CopyAtom.submod 2 64 17, 2),
  (CopyAtom.submod 2 64 12, 1),
  (CopyAtom.submod 4 8 64, 1),
  (CopyAtom.submod 4 8 16, 2),
  (CopyAtom.submod 4 16 67, 2),
  (CopyAtom.submod 4 16 11, 2),
  (CopyAtom.submod 4 32 64, 1),
  (CopyAtom.submod 4 64 51, 1),
  (CopyAtom.submod 4 64 11, 1),
  (CopyAtom.submod 8 16 103, 1),
  (CopyAtom.submod 8 16 39, 1),
  (CopyAtom.submod 8 16 7, 6),
  (CopyAtom.submod 8 16 2, 2),
  (CopyAtom.submod 8 16 1, 2),
  (CopyAtom.submod 8 32 71, 1),
  (CopyAtom.submod 8 32 70, 1),
  (CopyAtom.submod 8 32 22, 10),
  (CopyAtom.submod 8 64 23, 2),
  (CopyAtom.submod 8 64 2, 1),
  (CopyAtom.submod 8 64 1, 1),
  (CopyAtom.submod 16 64 47, 1),
  (CopyAtom.submod 32 64 31, 2),
  (CopyAtom.submod 32 64 16, 1),
  (CopyAtom.submod 32 64 3, 1)
]
def dfz2ProofTerms : List (CopyAtom × Int) := [
  (CopyAtom.ci 0, (-12)),
  (CopyAtom.copyEq 0 48 4, 1),
  (CopyAtom.copyEq 0 48 0, (-1)),
  (CopyAtom.copyEq 0 32 4, (-1)),
  (CopyAtom.copyEq 0 32 2, 1),
  (CopyAtom.copyEq 0 16 6, 10),
  (CopyAtom.copyEq 0 16 4, (-6)),
  (CopyAtom.copyEq 0 16 2, (-7)),
  (CopyAtom.copyEq 0 16 0, 3),
  (CopyAtom.ci 1, (-4)),
  (CopyAtom.copyEq 1 64 21, 4),
  (CopyAtom.copyEq 1 64 17, 2),
  (CopyAtom.copyEq 1 64 16, (-5)),
  (CopyAtom.copyEq 1 64 4, (-2)),
  (CopyAtom.copyEq 1 64 1, (-5)),
  (CopyAtom.copyEq 1 64 0, 6),
  (CopyAtom.submod 1 4 72, 1),
  (CopyAtom.submod 1 4 66, 1),
  (CopyAtom.submod 1 4 34, 1),
  (CopyAtom.submod 1 4 24, 2),
  (CopyAtom.submod 1 16 110, 1),
  (CopyAtom.submod 1 16 64, 4),
  (CopyAtom.submod 1 16 46, 2),
  (CopyAtom.submod 1 16 38, 1),
  (CopyAtom.submod 1 16 4, 4),
  (CopyAtom.submod 1 32 70, 1),
  (CopyAtom.submod 1 32 64, 1),
  (CopyAtom.submod 1 32 30, 8),
  (CopyAtom.submod 1 32 14, 2),
  (CopyAtom.submod 1 64 10, 1),
  (CopyAtom.submod 2 8 64, 1),
  (CopyAtom.submod 2 8 16, 2),
  (CopyAtom.submod 2 16 13, 2),
  (CopyAtom.submod 2 32 65, 1),
  (CopyAtom.submod 2 64 52, 1),
  (CopyAtom.submod 2 64 17, 2),
  (CopyAtom.submod 2 64 13, 1),
  (CopyAtom.submod 4 16 96, 1),
  (CopyAtom.submod 4 16 67, 2),
  (CopyAtom.submod 4 16 10, 2),
  (CopyAtom.submod 4 64 59, 1),
  (CopyAtom.submod 4 64 11, 1),
  (CopyAtom.submod 8 16 102, 1),
  (CopyAtom.submod 8 16 71, 1),
  (CopyAtom.submod 8 16 7, 6),
  (CopyAtom.submod 8 16 4, 2),
  (CopyAtom.submod 8 16 1, 2),
  (CopyAtom.submod 8 32 71, 1),
  (CopyAtom.submod 8 32 23, 1),
  (CopyAtom.submod 8 32 22, 10),
  (CopyAtom.submod 8 64 35, 1),
  (CopyAtom.submod 8 64 23, 1),
  (CopyAtom.submod 8 64 4, 1),
  (CopyAtom.submod 8 64 1, 1),
  (CopyAtom.submod 16 64 43, 1),
  (CopyAtom.submod 32 64 31, 2),
  (CopyAtom.submod 32 64 16, 1),
  (CopyAtom.submod 32 64 4, 1)
]
def e3ProofTerms : List (CopyAtom × Int) := [
  (CopyAtom.ci 0, (-20)),
  (CopyAtom.copyEq 0 48 2, 4),
  (CopyAtom.copyEq 0 48 0, (-4)),
  (CopyAtom.copyEq 0 32 4, 4),
  (CopyAtom.copyEq 0 32 2, (-4)),
  (CopyAtom.copyEq 0 16 6, 12),
  (CopyAtom.copyEq 0 16 4, (-8)),
  (CopyAtom.copyEq 0 16 2, (-8)),
  (CopyAtom.copyEq 0 16 0, 4),
  (CopyAtom.ci 1, (-6)),
  (CopyAtom.copyEq 1 64 21, 6),
  (CopyAtom.copyEq 1 64 17, 4),
  (CopyAtom.copyEq 1 64 16, (-8)),
  (CopyAtom.copyEq 1 64 4, (-4)),
  (CopyAtom.copyEq 1 64 1, (-8)),
  (CopyAtom.copyEq 1 64 0, 10),
  (CopyAtom.ci 2, (-4)),
  (CopyAtom.copyEq 2 128 19, 4),
  (CopyAtom.copyEq 2 128 17, 4),
  (CopyAtom.copyEq 2 128 16, (-7)),
  (CopyAtom.copyEq 2 128 2, (-2)),
  (CopyAtom.copyEq 2 128 1, (-7)),
  (CopyAtom.copyEq 2 128 0, 8),
  (CopyAtom.submod 1 2 148, 1),
  (CopyAtom.submod 1 2 136, 1),
  (CopyAtom.submod 1 2 72, 1),
  (CopyAtom.submod 1 2 52, 3),
  (CopyAtom.submod 1 4 114, 1),
  (CopyAtom.submod 1 4 66, 2),
  (CopyAtom.submod 1 4 50, 3),
  (CopyAtom.submod 1 16 128, 6),
  (CopyAtom.submod 1 16 96, 1),
  (CopyAtom.submod 1 16 70, 1),
  (CopyAtom.submod 1 16 36, 3),
  (CopyAtom.submod 1 16 14, 1),
  (CopyAtom.submod 1 16 4, 8),
  (CopyAtom.submod 1 32 132, 1),
  (CopyAtom.submod 1 32 82, 1),
  (CopyAtom.submod 1 32 66, 1),
  (CopyAtom.submod 1 32 30, 13),
  (CopyAtom.submod 1 32 16, 2),
  (CopyAtom.submod 1 32 2, 2),
  (CopyAtom.submod 1 64 12, 1),
  (CopyAtom.submod 1 128 62, 1),
  (CopyAtom.submod 2 16 160, 1),
  (CopyAtom.submod 2 16 141, 1),
  (CopyAtom.submod 2 16 140, 1),
  (CopyAtom.submod 2 16 97, 1),
  (CopyAtom.submod 2 16 33, 2),
  (CopyAtom.submod 2 64 36, 1),
  (CopyAtom.submod 2 64 13, 1),
  (CopyAtom.submod 2 64 4, 2),
  (CopyAtom.submod 2 128 117, 1),
  (CopyAtom.submod 2 128 12, 1),
  (CopyAtom.submod 4 8 144, 1),
  (CopyAtom.submod 4 8 64, 1),
  (CopyAtom.submod 4 16 75, 2),
  (CopyAtom.submod 4 16 67, 1),
  (CopyAtom.submod 4 16 66, 1),
  (CopyAtom.submod 4 32 128, 1),
  (CopyAtom.submod 4 32 64, 1),
  (CopyAtom.submod 4 32 1, 2),
  (CopyAtom.submod 4 64 51, 1),
  (CopyAtom.submod 4 64 11, 1),
  (CopyAtom.submod 4 128 50, 1),
  (CopyAtom.submod 4 128 17, 2),
  (CopyAtom.submod 4 128 11, 1),
  (CopyAtom.submod 8 16 133, 1),
  (CopyAtom.submod 8 16 128, 1),
  (CopyAtom.submod 8 16 67, 2),
  (CopyAtom.submod 8 16 7, 16),
  (CopyAtom.submod 8 32 215, 3),
  (CopyAtom.submod 8 32 150, 1),
  (CopyAtom.submod 8 32 87, 3),
  (CopyAtom.submod 8 32 23, 1),
  (CopyAtom.submod 8 32 22, 12),
  (CopyAtom.submod 8 64 151, 3),
  (CopyAtom.submod 8 64 23, 1),
  (CopyAtom.submod 8 64 2, 1),
  (CopyAtom.submod 8 64 1, 1),
  (CopyAtom.submod 8 128 23, 2),
  (CopyAtom.submod 8 128 2, 1),
  (CopyAtom.submod 8 128 1, 1),
  (CopyAtom.submod 16 64 38, 1),
  (CopyAtom.submod 16 128 101, 1),
  (CopyAtom.submod 32 64 23, 4),
  (CopyAtom.submod 32 64 16, 1),
  (CopyAtom.submod 32 64 2, 1),
  (CopyAtom.submod 32 128 87, 2),
  (CopyAtom.submod 32 128 16, 1),
  (CopyAtom.submod 32 128 2, 1),
  (CopyAtom.submod 64 128 63, 1),
  (CopyAtom.submod 64 128 37, 1),
  (CopyAtom.submod 64 128 23, 2)
]

theorem dfz1_copy_proof_valid :
    evalScaledTerms dfzRecipe dfz1ProofTerms = some (normalizeTarget 2 dfz1Target) := by
  decide

theorem dfz2_copy_proof_valid :
    evalScaledTerms dfzRecipe dfz2ProofTerms = some (normalizeTarget 2 dfz2Target) := by
  decide

theorem matus_E3_copy_proof_valid :
    evalScaledTerms e3Recipe e3ProofTerms = some (normalizeTarget 2 e3Target) := by
  decide


/-- Quadratic polynomial `c2*k^2 + c1*k + c0` with exact integer coefficients. -/
structure Poly2 where
  c2 : Int
  c1 : Int
  c0 : Int
  deriving BEq, Repr

def polyAdd (p q : Poly2) : Poly2 := ⟨p.c2 + q.c2, p.c1 + q.c1, p.c0 + q.c0⟩
def polyScale (s : Int) (p : Poly2) : Poly2 := ⟨s * p.c2, s * p.c1, s * p.c0⟩
def polyIsZero (p : Poly2) : Bool := p.c2 == 0 && p.c1 == 0 && p.c0 == 0

def addMaskPoly (m : Nat) (p : Poly2) (acc : List (Nat × Poly2)) : List (Nat × Poly2) :=
  if m == 0 || polyIsZero p then acc
  else
    let rec go : List (Nat × Poly2) → List (Nat × Poly2)
      | [] => [(m, p)]
      | (k, cur) :: rest =>
        if k == m then
          let np := polyAdd cur p
          if polyIsZero np then rest else (k, np) :: rest
        else if m < k then
          (m, p) :: (k, cur) :: rest
        else
          (k, cur) :: go rest
    go acc

def ekStepTerms : List (CopyAtom × Int × Int × Int) := [
  (CopyAtom.ci 0, (-2), (-4), 4),
  (CopyAtom.copyEq 0 16 6, 0, 4, 2),
  (CopyAtom.copyEq 0 16 4, 0, (-2), (-2)),
  (CopyAtom.copyEq 0 16 2, 0, (-2), (-2)),
  (CopyAtom.copyEq 0 16 0, 0, 0, 2),
  (CopyAtom.submod 1 2 24, 0, 0, 2),
  (CopyAtom.submod 1 16 12, 0, 2, 0),
  (CopyAtom.submod 1 16 4, 1, 1, (-2)),
  (CopyAtom.submod 1 16 2, 1, 1, (-2)),
  (CopyAtom.submod 2 16 13, 0, 2, 0),
  (CopyAtom.submod 4 8 16, 0, 0, 2),
  (CopyAtom.submod 4 16 11, 0, 2, 0),
  (CopyAtom.submod 8 16 7, 2, 0, (-4)),
  (CopyAtom.submod 8 16 2, 0, 2, 0),
  (CopyAtom.submod 8 16 1, 0, 2, 0)
]

def ekSymbolicTarget (scale : Int) : List (Nat × Poly2) :=
  -- 2 * (E_k(1,2,4,8) - E_{k-1}(17,18,20,8)) scaled by (scale / 2); note step_lcm is even (2)
  let half := scale / 2
  let addCmi (a b c : Nat) (p : Poly2) (acc : List (Nat × Poly2)) : List (Nat × Poly2) :=
    (cmiTerms a b c).foldl (fun st (m, s) => addMaskPoly m (polyScale (s * half) p) st) acc
  -- 2 * co_k:
  -- [-2k, k^2+3k-2, k^2+k-2, 2, 2k, 0, 0, 2k, 0, 0]
  let st := []
  let st := addCmi 1 2 0 ⟨0, -2, 0⟩ st
  let st := addCmi 1 2 4 ⟨1, 3, -2⟩ st
  let st := addCmi 1 4 2 ⟨1, 1, -2⟩ st
  let st := addCmi 2 4 1 ⟨0, 0, 2⟩ st
  let st := addCmi 1 2 8 ⟨0, 2, 0⟩ st
  let st := addCmi 4 8 0 ⟨0, 2, 0⟩ st
  -- -2 * co_{k-1} on (17, 18, 20, 8):
  -- +[2k-2, -(k^2+k-4), -(k^2-k-2), -2, -2k+2, 0, 0, -2k+2, 0, 0]
  let st := addCmi 17 18 0 ⟨0, 2, -2⟩ st
  let st := addCmi 17 18 20 ⟨-1, -1, 4⟩ st
  let st := addCmi 17 20 18 ⟨-1, 1, 2⟩ st
  let st := addCmi 18 20 17 ⟨0, 0, -2⟩ st
  let st := addCmi 17 18 8 ⟨0, -2, 2⟩ st
  let st := addCmi 20 8 0 ⟨0, -2, 2⟩ st
  st

def checkEkStep : Bool :=
  let (steps, allMask) := stepInfo ekStepRecipe
  let rec go (rem : List (CopyAtom × Int × Int × Int)) (acc : List (Nat × Poly2)) : Option (List (Nat × Poly2)) :=
    match rem with
    | [] => some acc
    | (atom, c2, c1, c0) :: rest =>
      match evalCopyAtom steps allMask atom with
      | none => none
      | some (isIneq, kvs) =>
        let posOk := !isIneq || (c2 >= 0 && 8 * c2 + c1 >= 0 && 16 * c2 + 4 * c1 + c0 > 0)
        if !posOk then none
        else
          let p : Poly2 := ⟨c2, c1, c0⟩
          let acc' := kvs.foldl (fun a (m, s) => addMaskPoly m (polyScale s p) a) acc
          go rest acc'
  match go ekStepTerms [] with
  | none => false
  | some res => (2 % 2 == 0) && res == ekSymbolicTarget 2

theorem matus_Ek_inductive_step_all_k : checkEkStep = true := by
  decide

/-- Algebraic positivity of `c2*k^2 + c1*k + c0 > 0` for all `k >= 4` under shifted-Taylor nonnegativity. -/
theorem quad_pos_of_nonneg (c2 c1 c0 : Int) (k : Nat) (hk : 4 ≤ k)
    (h2 : 0 ≤ c2) (h1 : 0 ≤ 8 * c2 + c1) (h0 : 0 < 16 * c2 + 4 * c1 + c0) :
    0 < c2 * (k : Int) * (k : Int) + c1 * (k : Int) + c0 := by
  have ht : 0 ≤ (k : Int) - 4 := Int.sub_nonneg.mpr (Int.ofNat_le.mpr hk)
  have ht2 : 0 ≤ ((k : Int) - 4) * ((k : Int) - 4) := Int.mul_nonneg ht ht
  have term2 : 0 ≤ c2 * (((k : Int) - 4) * ((k : Int) - 4)) := Int.mul_nonneg h2 ht2
  have term1 : 0 ≤ (8 * c2 + c1) * ((k : Int) - 4) := Int.mul_nonneg h1 ht
  have hsum : 0 < c2 * (((k : Int) - 4) * ((k : Int) - 4)) + (8 * c2 + c1) * ((k : Int) - 4) + (16 * c2 + 4 * c1 + c0) :=
    Int.add_pos_of_nonneg_of_pos (Int.add_nonneg term2 term1) h0
  have hid : c2 * (((k : Int) - 4) * ((k : Int) - 4)) + (8 * c2 + c1) * ((k : Int) - 4) + (16 * c2 + 4 * c1 + c0) =
             c2 * (k : Int) * (k : Int) + c1 * (k : Int) + c0 := by
    simp only [Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_assoc]
    have h4a : c2 * ((k : Int) * 4) = 4 * (c2 * (k : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (c2 * (k : Int)) 4]
    have h4b : c2 * (4 * (k : Int)) = 4 * (c2 * (k : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm c2 4, Int.mul_assoc]
    have h8k : 8 * (c2 * (k : Int)) = 4 * (c2 * (k : Int)) + 4 * (c2 * (k : Int)) := by omega
    have h16 : c2 * (4 * 4) = 16 * c2 := by
      rw [Int.mul_comm c2 (4 * 4)]; rfl
    have h32 : 8 * (c2 * 4) = 32 * c2 := by
      rw [Int.mul_comm c2 4, ← Int.mul_assoc]; rfl
    have h4c : c1 * 4 = 4 * c1 := Int.mul_comm c1 4
    rw [h4a, h4b, h8k, h16, h32, h4c]
    omega
  rw [← hid]
  exact hsum


/-! ## 7D Unimodular Z-Span, Difference-Injectivity Closure, and Orbit Witnesses -/

structure FlatWitness where
  m1 : List (List Int)
  diffSteps : List (Nat × List Int)
  m2 : List (List Int)

def checkDiffSteps (base : List Vec7) : List (Nat × List Int) → Option (List Vec7)
  | [] => some base
  | (vIdx, coeffs) :: rest =>
    match listGet? vertices vIdx with
    | none => none
    | some (x, y) =>
      if coeffs.length == base.length && linComb coeffs base == vecSub x y then
        checkDiffSteps (base ++ [x]) rest
      else none

def checkFlatWitness (raw canon : List Vec7) (w : FlatWitness) : Bool :=
  checkMatEq w.m1 canon raw &&
  match checkDiffSteps raw w.diffSteps with
  | none => false
  | some extended => checkMatEq w.m2 extended canon

def orbitReps : List (List Vec7) := [

  [],
  [⟨0, 0, 0, 1, 0, 0, 0⟩],
  [⟨0, 0, 1, 0, 0, (-1), 0⟩],
  [⟨0, 0, 1, 1, 0, 0, 0⟩],
  [⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩],
  [⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨0, 0, 1, (-1), 0, (-1), 0⟩],
  [⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨0, 0, 0, 1, (-1), 0, 0⟩],
  [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩],
  [⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩],
  [⟨0, 0, 1, 0, (-1), 0, 0⟩],
  [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨0, 1, 0, 0, (-1), 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩],
  [⟨1, (-1), 1, (-1), 0, (-1), 0⟩],
  [⟨1, (-1), 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩],
  [⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩],
  [⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩],
  [⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩],
  [⟨0, 1, (-1), (-1), (-1), 0, 0⟩],
  [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩],
  [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩],
  [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩],
  [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩],
  [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 1, 1, 0, 0, 0⟩],
  [⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, (-1), 1, 0, 2, 0⟩],
  [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩],
  [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩],
  [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩],
  [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩],
  [⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩],
  [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩],
  [⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩]
]


structure CanonEntry where
  flat : List Vec7
  orbitId : Nat
  path : List (Nat × List Vec7 × FlatWitness)

def canonFlats : List CanonEntry := [

  ⟨[], 0, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩], 1, [(1, [⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩], 2, [(0, [⟨0, 1, 0, 0, (-1), 0, 0⟩], ⟨[[1]], [], [[1]]⟩), (1, [⟨0, 0, 1, 0, 0, (-1), 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨1, 1, 0, 0, 0, 0, 0⟩], 3, [(1, [⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩], 4, [(0, [⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (1, [⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩)]⟩,
  ⟨[⟨0, 0, 0, 0, 0, 0, 1⟩], 5, []⟩,
  ⟨[⟨0, 0, 1, (-1), 0, 0, (-1)⟩], 6, [(0, [⟨0, 0, 1, (-1), 0, (-1), 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 7, []⟩,
  ⟨[⟨0, 0, 0, 1, (-1), 0, 0⟩], 8, []⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩], 2, [(1, [⟨0, 0, 1, 0, 0, (-1), 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 9, []⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩], 1, []⟩,
  ⟨[⟨0, 0, 1, 0, 0, (-1), 0⟩], 2, []⟩,
  ⟨[⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 10, []⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, (-1)⟩], 11, [(0, [⟨0, 1, 0, 0, 0, (-1), 0⟩], ⟨[[1]], [], [[1]]⟩), (1, [⟨0, 0, 1, 0, (-1), 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 12, []⟩,
  ⟨[⟨0, 1, 0, 1, (-1), 0, 1⟩], 3, [(0, [⟨0, 1, 0, 1, 0, 1, 0⟩], ⟨[[1]], [], [[1]]⟩), (2, [⟨0, 1, 0, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩), (4, [⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 13, [(0, [⟨0, 1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (2, [⟨0, 1, 0, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (0, [⟨0, 1, 0, 0, (-1), 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, (-1), 1, (-1), 0, (-1), 0⟩], 14, []⟩,
  ⟨[⟨1, (-1), 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 15, []⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩], 3, [(3, [⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 16, [(3, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩)]⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 17, []⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 18, [(0, [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (1, [⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 19, [(0, [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩), (1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[0, 1, 0], [1, 0, 0], [0, 0, 1]], [], [[0, 1, 0], [1, 0, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 20, []⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 21, []⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 22, []⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 23, []⟩,
  ⟨[⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 24, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 25, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 0, 1, 0], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 1, 0], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]]⟩), (1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0]], [], [[0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0]]⟩), (0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0, 1, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 1, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 26, []⟩,
  ⟨[⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 27, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 28, []⟩,
  ⟨[⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 29, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 30, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 31, []⟩,
  ⟨[⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 32, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 33, []⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 17, [(0, [⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 25, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0, 1, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 1, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, (-1), (-1), 0, 0, 0⟩], 34, [(0, [⟨0, 1, (-1), (-1), (-1), 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 35, [(0, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩], 36, [(0, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 1, 0, 1, 0⟩], 3, [(2, [⟨0, 1, 0, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩), (4, [⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 1, 0, 1, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩], 37, [(2, [⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (4, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩), (0, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩], 38, [(1, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩)]⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 10, [(2, [⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨0, 0, 1, (-1), 0, (-1), 0⟩], 6, []⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 7, [(0, [⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 39, []⟩,
  ⟨[⟨0, 0, 1, 1, 0, 0, 0⟩], 3, []⟩,
  ⟨[⟨1, 1, 0, 1, 0, 0, 0⟩], 40, [(1, [⟨1, 0, 1, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨1, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], 41, [(3, [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, 0, 0, 0⟩], ⟨[[1, 1], [1, 0]], [], [[0, 1], [1, (-1)]]⟩), (2, [⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, (-1), 1, 0, 2, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 4, [(0, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (4, [⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (2, [⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 42, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 43, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[0, 0, 1], [0, 1, 0], [1, 0, 0]], [], [[0, 0, 1], [0, 1, 0], [1, 0, 0]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 44, [(0, [⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩), (1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]⟩), (0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, (-1)]], [], [[1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, (-1)]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 45, [(0, [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩), (1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 46, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 47, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 42, [(0, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, (-1), 0], [0, 1, 0, 0], [0, 0, (-1), 0], [0, 0, 0, 1]], [], [[1, 0, (-1), 0], [0, 1, 0, 0], [0, 0, (-1), 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 48, []⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 38, []⟩,
  ⟨[⟨0, 0, 0, 1, 1, 0, 0⟩], 8, [(0, [⟨0, 0, 0, 1, (-1), 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 49, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 1]], [], [[0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 50, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 1, 0], [1, 0, 0], [0, 0, 1]], [], [[0, 1, 0], [1, 0, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 51, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 35, [(0, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩), (2, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩), (0, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 52, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 53, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 54, []⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], 37, []⟩,
  ⟨[⟨1, 0, 1, 1, 1, 0, 0⟩, ⟨0, 1, (-1), (-1), (-1), 0, 0⟩], 41, [(0, [⟨1, 0, 1, 1, 0, 0, 0⟩, ⟨0, 1, (-1), (-1), 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (4, [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, 0, 0, 0⟩], ⟨[[1, 1], [0, (-1)]], [], [[1, 1], [0, (-1)]]⟩), (2, [⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, (-1), 1, 0, 2, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, (-1), (-1), (-1), 0, 0⟩], 34, []⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], 55, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 33, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 1, 0], [1, 0, 0], [0, 0, 1]], [], [[0, 1, 0], [1, 0, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 56, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 57, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 58, [(1, [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 1, 0], [1, 0, 0], [0, 0, 1]], [], [[0, 1, 0], [1, 0, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 18, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 59, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 60, []⟩,
  ⟨[⟨0, 1, 0, 1, (-1), 0, 0⟩], 3, [(0, [⟨0, 1, 0, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩), (4, [⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, (-1), 0, 0⟩], 61, [(1, [⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 1, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 37, [(0, [⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (4, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩), (0, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 15, [(1, [⟨1, (-1), 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩)]⟩,
  ⟨[⟨0, 1, (-1), 1, (-1), 0, 0⟩], 34, [(0, [⟨0, 1, (-1), 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩), (4, [⟨0, 1, (-1), (-1), 0, 0, 0⟩], ⟨[[(-1)]], [], [[(-1)]]⟩), (0, [⟨0, 1, (-1), (-1), (-1), 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 62, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 47, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 44, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, (-1)]], [], [[1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, (-1)]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, (-1), 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 24, [(1, [⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 1, 0], [(-1), 0, 0], [0, 0, 1]], [], [[0, (-1), 0], [1, 0, 0], [0, 0, 1]]⟩), (0, [⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 63, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 63, [(1, [⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[0, 0, 1], [0, 1, 0], [1, 0, 0]], [], [[0, 0, 1], [0, 1, 0], [1, 0, 0]]⟩), (0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩), (2, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 30, [(2, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 64, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 57, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 65, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 63, [(2, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 65, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], [], [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 43, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 49, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 25, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 66, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 67, []⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 68, [(0, [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 0, 1, 0], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 1, 0], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]]⟩), (1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0]], [], [[0, 0, 1, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0]]⟩), (0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0, 1, 0], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 1, 0], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 69, [(0, [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, (-1), 0], [0, 0, 0, 1]], [], [[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, (-1), 0], [0, 0, 0, 1]]⟩), (1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], [], [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]⟩), (0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 1, 0], [0, 1, (-1), 0], [0, 0, (-1), 0], [0, 0, 0, 1]], [], [[1, 0, 1, 0], [0, 1, (-1), 0], [0, 0, (-1), 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 70, []⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], 16, [(0, [⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (2, [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (3, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 1, 1, 0, 0⟩], 40, [(0, [⟨1, 0, 1, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 71, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], 16, []⟩,
  ⟨[⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 16, [(2, [⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (3, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 1, 0, 0, 0⟩], 40, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 72, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩], 16, [(4, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 1, (-1), 0, 0⟩], 16, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (4, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 19, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 51, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 45, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 55, [(4, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1, 0, 0], [0, 0, 1], [0, 1, 0]], [], [[1, 0, 0], [0, 0, 1], [0, 1, 0]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 68, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0, 1, 0], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 1, 0], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, (-1), 0], [0, 0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩], 61, []⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 1, 0⟩], 61, [(2, [⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 58, []⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 22, [(0, [⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0], [0, (-1), 0], [0, 0, 1]], [], [[1, 0, 0], [0, (-1), 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 19, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[0, 1, 0], [1, 0, 0], [0, 0, 1]], [], [[0, 1, 0], [1, 0, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 69, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], [], [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]⟩), (0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 1, 0], [0, 1, (-1), 0], [0, 0, (-1), 0], [0, 0, 0, 1]], [], [[1, 0, 1, 0], [0, 1, (-1), 0], [0, 0, (-1), 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 66, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, (-1), 0], [0, 0, 0, 1]], [], [[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, (-1), 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 23, [(0, [⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, (-1), 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, (-1), 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 71, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 0, 1, 0, 1, 0, 0⟩], 11, [(0, [⟨0, 0, 1, 0, (-1), 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 29, [(0, [⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 13, [(0, [⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, (-1), 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (1, [⟨0, 1, 0, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩), (0, [⟨0, 1, 0, 0, (-1), 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩], 1, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩), (1, [⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 30, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 17, [(1, [⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (0, [⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 12, [(1, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 1, 0], [1, 0, 0], [0, 0, 1]], [], [[0, 1, 0], [1, 0, 0], [0, 0, 1]]⟩), (0, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 72, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 43, [(2, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 4, [(2, [⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 73, []⟩,
  ⟨[⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 32, [(0, [⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], 13, []⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 52, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩), (1, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 49, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 63, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩), (2, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 4, [(3, [⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩), (2, [⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 4, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (3, [⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩), (2, [⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 1, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 55, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩), (4, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[1, 0, 0], [0, 0, 1], [0, 1, 0]], [], [[1, 0, 0], [0, 0, 1], [0, 1, 0]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 64, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]], [], [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 35, [(0, [⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩), (1, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[0, 0, 1], [0, 1, 0], [1, 0, 0]], [], [[0, 0, 1], [0, 1, 0], [1, 0, 0]]⟩), (0, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 35, [(2, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩), (0, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 36, [(2, [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (0, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 64, [(2, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 55, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[0, 0, 1], [0, 1, 0], [1, 0, 0]], [], [[0, 0, 1], [0, 1, 0], [1, 0, 0]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], 55, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 67, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0, 0, 1, 0], [0, 1, 0, 0, (-1), 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, (-1), 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 1, 0], [0, 1, 0, 0, (-1), 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, (-1), 0], [0, 0, 0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], 64, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 44, []⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 53, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[1, 0, 0, 0, 1], [0, 1, 0, 0, (-1)], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, (-1)]], [], [[1, 0, 0, 0, 1], [0, 1, 0, 0, (-1)], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, (-1)]]⟩), (1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 1]], [], [[0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, 0, (-1)⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 24, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, (-1), 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[1, 0, 1], [0, 1, 0], [0, 0, (-1)]], [], [[1, 0, 1], [0, 1, 0], [0, 0, (-1)]]⟩), (1, [⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[0, 1, 0], [(-1), 0, 0], [0, 0, 1]], [], [[0, (-1), 0], [1, 0, 0], [0, 0, 1]]⟩), (0, [⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 45, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 55, [(3, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], ⟨[[0, 0, 1], [0, 1, 0], [1, 0, 0]], [], [[0, 0, 1], [0, 1, 0], [1, 0, 0]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 1, 0⟩], 11, [(1, [⟨0, 0, 1, 0, 1, 0, 0⟩], ⟨[[1]], [], [[1]]⟩), (0, [⟨0, 0, 1, 0, (-1), 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0⟩], 29, [(1, [⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩), (0, [⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 13, [(2, [⟨0, 1, 0, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩), (0, [⟨0, 1, 0, 0, (-1), 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 70, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[0, 0, 1], [0, 1, 0], [1, 0, 0]], [], [[0, 0, 1], [0, 1, 0], [1, 0, 0]]⟩)]⟩,
  ⟨[⟨0, 0, 0, 1, 0, 1, 0⟩], 1, [(2, [⟨0, 0, 0, 1, 0, 0, 0⟩], ⟨[[1]], [], [[1]]⟩)]⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 12, [(0, [⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 31, [(1, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], ⟨[[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 33, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩)]⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 57, [(0, [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩)]⟩
]


def checkOrbitPath (cur : List Vec7) (target : List Vec7) : List (Nat × List Vec7 × FlatWitness) → Bool
  | [] => cur == target
  | (sIdx, nxt, wit) :: rest =>
    sIdx < 5 && symGuardFlat sIdx cur &&
    checkFlatWitness (cur.map (applySym sIdx)) nxt wit &&
    checkOrbitPath nxt target rest

def checkCanonEntry (entry : CanonEntry) : Bool :=
  match listGet? orbitReps entry.orbitId with
  | none => false
  | some rep => checkOrbitPath entry.flat rep entry.path

theorem all_canon_flat_orbit_witnesses_valid :
    canonFlats.all checkCanonEntry = true := by
  decide


structure RawEntry where
  raw : List Vec7
  canonId : Nat
  wit : FlatWitness

def rawFlats : List RawEntry := [

  ⟨[], 0, ⟨[], [], []⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩], 1, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩], 2, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨1, 1, 0, 0, 0, 0, 0⟩], 3, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩], 4, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 0, 0, 0, 1⟩], 5, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 1, (-1), 0, 0, (-1)⟩], 6, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, (-1), 0, 0, (-1)⟩], 7, ⟨[[0, 0, 1], [1, (-1), (-1)]], [(3, [(-1), (-1)])], [[1, 1, 1], [0, 0, 1], [1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, (-1), 0, 0⟩], 8, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩], 9, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, (-1), 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩], 10, ⟨[[0, 1, (-1)], [1, 0, (-1)]], [(2, [1, (-1)])], [[(-1), 1, 1], [0, 0, 1], [(-1), 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩], 11, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, (-1), 0⟩], 12, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩], 13, ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, (-1)⟩], 14, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, (-1)⟩], 15, ⟨[[0, 1, 0], [1, 0, (-1)]], [(11, [1, (-1)])], [[(-1), 1, 1], [1, 0, 0], [(-1), 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 1, (-1), 0, 1⟩], 16, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 1, (-1), 0, 1⟩], 17, ⟨[[0, 1], [1, 1]], [], [[(-1), 1], [1, 0]]⟩⟩,
  ⟨[⟨1, (-1), 1, (-1), 0, (-1), 0⟩], 18, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, (-1), 1, (-1), 0, (-1), 0⟩], 19, ⟨[[0, 1], [1, (-1)]], [], [[1, 1], [1, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩], 20, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩], 21, ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 22, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 23, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 22, ⟨[[1, 0], [0, 1], [0, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 23, ⟨[[1, 0], [0, 1], [0, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 24, ⟨[[0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 0, 1], [0, 0, 1]], [], [[0, 0, 1, 0, 0], [1, 0, 0, 0, 0], [0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 25, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 15, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 25, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 15, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 26, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 27, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 7, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 27, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 7, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 28, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 29, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 29, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 30, ⟨[[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, (-1), 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]], [(0, [0, (-1), 0, 1, 0, 0, 0, 0])], [[0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, (-1), 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 31, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 32, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 31, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 32, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 33, ⟨[[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, (-1), 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [(0, [0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0])], [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 34, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 35, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 34, ⟨[[1, 0], [0, 1], [0, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 35, ⟨[[1, 0], [0, 1], [0, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 36, ⟨[[0, 1, 0, (-1)], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 1, 0]], [(5, [(-1), 0, 1, 0, 0])], [[0, 0, 1, 0, 0, 0], [1, 0, (-1), 0, 0, 1], [0, 0, 0, 1, 0, 0], [0, 0, (-1), 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 37, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 38, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 39, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 37, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 38, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 40, ⟨[[0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]], [(5, [(-1), 0, 0, 1, 0, 0, 0, 0])], [[0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, (-1), 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, (-1), 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, (-1), (-1), 0, 0, 0⟩], 41, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, (-1), (-1), 0, 0, 0⟩], 42, ⟨[[0, 1, 0], [1, (-1), (-1)]], [(8, [(-1), (-1)])], [[1, 1, 1], [1, 0, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩], 43, ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 1, 0, 1, 0⟩], 44, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, 0, 1, 0, 1, 0⟩], 45, ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩], 46, ⟨[[0, 1], [1, 1]], [], [[(-1), 1], [1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 13, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 47, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, (-1), 0, (-1), 0⟩], 48, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, (-1), 0⟩], 13, ⟨[[1, 0], [0, 1], [1, (-1)]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 1, (-1), 0, (-1), 0⟩], 47, ⟨[[1, 0], [0, 1], [1, (-1)]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 1, (-1), 0, (-1), 0⟩], 49, ⟨[[1, 0, (-1)], [0, 1, 0], [1, 0, 0], [0, 1, 1], [1, (-1), (-1)]], [], [[0, 0, 1, 0, 0], [1, 0, (-1), 1, 0], [(-1), 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 50, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 1, 0, 0, 0⟩], 51, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨1, 1, 0, 1, 0, 0, 0⟩], 52, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 1, 0, 1, 0, 0, 0⟩], 53, ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 10, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 54, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 15, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 1, 0]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 10, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, (-1)], [0, 1, 0]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 55, ⟨[[1, 0, (-1), 0], [0, 1, 0, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [1, 0, (-1), 0], [0, 1, 0, 0]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 56, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 56, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 57, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 1, 0]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 24, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 24, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 58, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 59, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 59, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 60, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 26, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 61, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 26, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 61, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, (-1), 0], [0, 1, 0, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 62, ⟨[[1, 0, (-1), 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 0, (-1), 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 1, 0]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 63, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 36, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 1, 0, 0⟩], 64, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 63, ⟨[[1, 0], [0, 1], [0, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 36, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 65, ⟨[[0, 1, 0, 0, (-1)], [0, 0, 0, 1, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 1]], [], [[0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 66, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 66, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 67, ⟨[[0, 1, 0, (-1)], [0, 0, 1, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 1]], [], [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 68, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 68, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 69, ⟨[[1, 0, 0, (-1)], [0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, (-1)], [0, 0, 1, 0]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 50, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 70, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 50, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 70, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 71, ⟨[[0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], 72, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 1, 1, 0, 0⟩, ⟨0, 1, (-1), (-1), (-1), 0, 0⟩], 73, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 1, (-1), (-1), (-1), 0, 0⟩], 74, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨0, 1, (-1), (-1), (-1), 0, 0⟩], 72, ⟨[[1, 0], [0, 1], [1, (-1)]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 1, 1, 0, 0⟩, ⟨0, 1, (-1), (-1), (-1), 0, 0⟩, ⟨0, 1, (-1), (-1), (-1), 0, 0⟩], 73, ⟨[[1, 0], [0, 1], [0, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 1, 1, 1, 0, 0⟩, ⟨0, 1, (-1), (-1), (-1), 0, 0⟩, ⟨0, 1, (-1), (-1), (-1), 0, 0⟩], 75, ⟨[[0, 1, 0], [0, 0, 1], [1, 0, 1], [0, 1, (-1)], [0, 1, (-1)]], [], [[(-1), 0, 1, 0, 1], [1, 0, 0, 1, (-1)], [1, 0, 0, 0, (-1)]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 76, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 77, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 10, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 76, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 78, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 79, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 80, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 10, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 79, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 67, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1], [0, 1, 1, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 1, 0, (-1), 0], [(-1), 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 62, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 81, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 62, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 81, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 82, ⟨[[0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1]], [], [[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 1, (-1), 0, 0⟩], 83, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 1, 0, 1, (-1), 0, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩], 84, ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 1, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 85, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 86, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 1, (-1), 1, (-1), 0, 0⟩], 87, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 1, 0, 1, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 85, ⟨[[1, 0], [0, 1], [1, (-1)]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 86, ⟨[[1, 0], [0, 1], [0, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 1, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 88, ⟨[[0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 1, (-1)], [0, 1, (-1)]], [], [[0, 0, 1, 0, 0], [1, 0, 0, 1, (-1)], [1, 0, 0, 0, (-1)]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 89, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 90, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, (-1), 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 91, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, (-1), 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 89, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, (-1), 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, (-1), 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 90, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, (-1), 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, (-1), 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 40, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, (-1)], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 1], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 1, (-1), 0, (-1)], [0, 0, 0, 1, 0]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, (-1), 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 92, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 93, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 94, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 92, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 93, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 95, ⟨[[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 96, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 97, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 98, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 96, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 97, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 70, ⟨[[1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 99, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 100, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 96, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, (-1)], [0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 99, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 101, ⟨[[1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, (-1)], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 0, 1, 0, (-1)], [0, 0, 0, 1, 0]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0, (-1), 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, (-1), 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 102, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 30, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 103, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 102, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 30, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 104, ⟨[[1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 105, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 106, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 102, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 105, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 104, ⟨[[1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 107, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], 108, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 1, 1, 0, 0⟩], 109, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 1, 1, 0, 0⟩], 107, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨1, 0, 1, 1, 1, 0, 0⟩], 108, ⟨[[1, 0], [0, 1], [1, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 0, 1, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨1, 0, 1, 1, 1, 0, 0⟩], 110, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [1, 1, 0, (-1)], [0, 0, 1, 1], [1, 1, 1, 0]], [], [[1, 0, 0, 1, 1, (-1)], [0, 1, 0, (-1), (-1), 1], [(-1), (-1), 0, 1, 1, 0], [1, 1, 0, (-1), 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩], 111, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 112, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 1, 0, 0, 0⟩], 113, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 1, 1, 0, 0, 0⟩], 111, ⟨[[1, 0], [0, 1], [1, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨1, 0, 1, 1, 0, 0, 0⟩], 112, ⟨[[1, 0], [0, 1], [1, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨1, 0, 1, 1, 0, 0, 0⟩], 92, ⟨[[1, 0, 0], [0, 1, 1], [1, 1, 0], [0, 0, 1], [1, 1, 1]], [], [[1, 0, 1, 1, (-1)], [(-1), 0, 0, (-1), 1], [0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 71, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 33, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 114, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 71, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 33, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0], [0, 1, 0, (-1), 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 82, ⟨[[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, (-1), 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, (-1), 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1]], [], [[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩], 115, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 1, (-1), 0, 0⟩], 116, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨1, 1, 0, 1, 0, 0, 0⟩], 115, ⟨[[1, 0], [0, 1], [1, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 1, (-1), 0, 0⟩, ⟨1, 1, 0, 1, 0, 0, 0⟩], 116, ⟨[[1, 0], [0, 1], [1, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 1, (-1), 0, 0⟩, ⟨1, 1, 0, 1, 0, 0, 0⟩], 117, ⟨[[1, 0, 0], [0, 1, 0], [1, 0, 1], [0, 1, (-1)], [1, 1, 0]], [], [[1, 0, 0, 0, 0], [(-1), 0, 1, 1, 0], [(-1), 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 118, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 119, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 120, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 118, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 119, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 121, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩], 122, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 1, 0⟩], 123, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨1, (-1), 1, (-1), 0, (-1), 0⟩], 122, ⟨[[1, 0], [0, 1], [1, (-1)]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 1, 0⟩, ⟨1, (-1), 1, (-1), 0, (-1), 0⟩], 123, ⟨[[1, 0], [0, 1], [1, (-1)]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 1, 0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 1, 0, 1, 0⟩, ⟨1, (-1), 1, (-1), 0, (-1), 0⟩], 124, ⟨[[1, 0, (-1)], [0, 1, 0], [1, 0, 0], [0, 1, 1], [1, (-1), (-1)]], [], [[0, 0, 1, 0, 0], [1, 0, (-1), 1, 0], [(-1), 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 125, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 126, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 127, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 128, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 96, ⟨[[1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0], [1, 0, 0, (-1), 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 40, ⟨[[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]], [], [[0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, (-1), 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 129, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, (-1), 0], [0, 1, 0, 0], [0, 0, 0, 1]], [], [[0, 1, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 130, ⟨[[1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, (-1), 0, 0], [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 40, ⟨[[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]], [], [[0, (-1), 0, 1, 0, 0, (-1), 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 40, ⟨[[1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]], [(5, [1, 0, 0, (-1), 0, 0])], [[1, 0, 0, 0, 0, 0, 0], [(-1), 0, 0, 1, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 40, ⟨[[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 40, ⟨[[1, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, (-1), 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, (-1), 0, 0, (-1), 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 40, ⟨[[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, (-1), 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]], [], [[0, (-1), 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩], 35, ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 1, 0, 0⟩], 131, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 132, ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 133, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 107, ⟨[[0, 0, 1], [1, 0, 0], [0, 1, 0]], [], [[0, 1, 0], [0, 0, 1], [1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩], 134, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩], 135, ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩], 136, ⟨[[1, 0], [1, 1]], [], [[1, 0], [(-1), 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩], 76, ⟨[[0, 1, 0], [1, 0, 0], [1, 0, 1]], [], [[0, 1, 0], [1, 0, 0], [0, (-1), 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩], 137, ⟨[[0, 1, 1], [1, 0, 1]], [(1, [(-1), 1])], [[0, 0, 1], [1, (-1), 1], [0, 1, (-1)]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩], 36, ⟨[[0, 0, 1, 0], [0, 1, 0, 1], [1, 0, 0, 1]], [(1, [0, (-1), 1])], [[0, 0, 0, 1], [0, 1, (-1), 1], [1, 0, 0, 0], [0, 0, 1, (-1)]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩], 137, ⟨[[1, 0, 0], [0, 1, 1], [1, 0, 1]], [], [[1, 0, 0], [1, 1, (-1)], [(-1), 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩], 36, ⟨[[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 1], [1, 0, 0, 1]], [], [[0, 1, 0, 0], [0, 1, 1, (-1)], [1, 0, 0, 0], [0, (-1), 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 114, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, (-1), 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 138, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 33, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, (-1), 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(-1), 1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 138, ⟨[[1, (-1), 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 33, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, (-1), 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, (-1), 0, 1, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 139, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 71, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 71, ⟨[[1, (-1), 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0]], [], [[0, 0, 0, 0, 1, 0, 0], [(-1), 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 71, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, (-1), 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0]], [], [[0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 82, ⟨[[1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0]], [], [[0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, (-1), 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 82, ⟨[[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, (-1), 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(-1), 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 82, ⟨[[1, (-1), 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0]], [], [[(-1), 0, 0, 0, 1, (-1), 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, (-1), 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 82, ⟨[[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, (-1), 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, (-1), 0, 0, 1, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 1, 0]], [], [[0, 1, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0], [1, (-1), 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 140, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 77, ⟨[[1, 0], [0, 1], [1, 0]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 140, ⟨[[1, 0], [0, 1], [0, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 141, ⟨[[0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 1, 0], [0, 1, 0]], [], [[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 28, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 110, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 142, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 28, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 110, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 102, ⟨[[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 1, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], 143, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 144, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 1, 0, 0, (-1), 0, (-1)⟩], 143, ⟨[[1, 0], [0, 1], [1, 0]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, (-1), 0, (-1)⟩], 144, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, (-1)]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 1, 0, 0, (-1), 0, (-1)⟩], 145, ⟨[[0, 1, 0, 0, (-1)], [0, 0, 0, 1, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, 0, (-1)]], [], [[0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, (-1), 0], [0, 0, 0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 66, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 67, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 55, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 55, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 106, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 105, ⟨[[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 69, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 132, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 69, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 107, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 65, ⟨[[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 1], [0, 0, 0, 1, 0], [0, 0, 1, 0, 1], [0, 0, 0, 1, 0]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, (-1), 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, (-1), 0, 0, 0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 36, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 105, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 104, ⟨[[1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]], [], [[1, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 127, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 102, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 127, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 81, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1], [1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [1, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]], [], [[1, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 98, ⟨[[0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 0, 1]], [], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 135, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 146, ⟨[[0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 0, 1]], [], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 76, ⟨[[1, 0, 0], [0, 1, 0], [1, 0, 1], [0, 1, 0]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [(-1), 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 36, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1], [0, 0, 1, 0]], [], [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, (-1), 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 141, ⟨[[1, 0, 0], [0, 1, 0], [1, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [(-1), 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 107, ⟨[[1, 0, 0], [0, 0, 1], [0, 1, 0]], [], [[1, 0, 0], [0, 0, 1], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 36, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 1]], [], [[0, 0, 1, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [(-1), 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 36, ⟨[[1, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 1]], [(1, [1, 0, (-1)])], [[0, 0, 0, 1], [(-1), 0, 1, 1], [0, 1, 0, 0], [1, 0, 0, (-1)]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 36, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 1]], [], [[1, 0, 1, 0, (-1)], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [(-1), 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 36, ⟨[[1, 0, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 1]], [], [[1, 0, 0, 0, 0], [1, 0, (-1), 0, 1], [0, 1, 0, 0, 0], [(-1), 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 36, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 1]], [], [[0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, (-1), 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 147, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 98, ⟨[[0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 1, 0]], [], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 148, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 146, ⟨[[0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 1, 0]], [], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 137, ⟨[[1, 0, 0], [0, 1, 0], [1, 0, 1], [0, 1, 0]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [(-1), 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 36, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [1, 0, 0, 1], [0, 1, 0, 0]], [], [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, (-1), 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 68, ⟨[[0, 1, 0], [0, 0, 1], [1, (-1), 1]], [], [[1, (-1), 1], [1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 88, ⟨[[1, 0, 0], [0, 0, 1], [0, 1, (-1)]], [], [[1, 0, 0], [0, 1, 1], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 97, ⟨[[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 1, (-1), 1]], [], [[0, 0, 1, 0, 0], [1, (-1), 0, 0, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 149, ⟨[[1, 0, 0], [0, 0, 1], [0, 1, (-1)]], [], [[1, 0, 0], [0, 1, 1], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 150, ⟨[[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 1, (-1), 1]], [], [[0, 0, 1, 0, 0], [1, (-1), 0, 0, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 119, ⟨[[1, 0, 0, 0], [0, 0, 1, 0], [1, 0, 0, 1], [0, 0, 1, 0], [0, 1, (-1), (-1)]], [], [[1, 0, 0, 0, 0], [(-1), 1, 1, 0, 1], [0, 1, 0, 0, 0], [(-1), 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, (-1), 1, (-1), 0, 0⟩], 65, ⟨[[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 0, 1], [0, 0, 1, 0, 0], [0, 1, (-1), 1, (-1)]], [], [[0, 0, 1, 0, 0, 0, 0], [0, (-1), (-1), 1, 1, 0, 1], [0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, (-1), 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩], 4, ⟨[[1, 0], [0, 1], [1, 0]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩], 147, ⟨[[1, 0], [0, 1], [1, 0]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩], 151, ⟨[[1, 0, 0], [0, 1, 0], [1, 0, 0], [0, 0, 1], [1, 0, 0]], [], [[0, 0, 1, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 151, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 152, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 0], [0, 1, 0]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 153, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], 154, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 154, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 150, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 155, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨1, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 65, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 0, 0, 0, 1], [0, 1, 0, 0, (-1)], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [1, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [(-1), 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [(-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩], 65, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 1, 1, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0]], [], [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩], 95, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 1], [1, 0, 0, 0], [0, 1, 0, 0]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩], 156, ⟨[[0, 0, 1], [1, 0, 0], [0, 1, 0]], [], [[0, 1, 0], [0, 0, 1], [1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩], 157, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, (-1)], [0, 0, 0, 1, 0, 1], [0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], [], [[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, (-1), 0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩], 157, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 0], [0, 1, 0, 0, (-1), 0]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩], 158, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 1], [1, 0, 0, 0], [0, 1, 0, 0]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩], 75, ⟨[[0, 0, 1], [1, 0, 0], [0, 1, 0]], [], [[0, 1, 0], [0, 0, 1], [1, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩], 82, ⟨[[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, (-1), 0, 0], [0, 0, 1, 0, 0, 0, (-1)], [0, 0, 0, 1, 0, 0, 1], [0, 0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, (-1), 0, 0]], [], [[0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1)], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, (-1), 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 77, ⟨[[1, 0], [0, 1], [1, 1]], [], [[1, 0, 0], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 10, ⟨[[0, 1, 0], [0, 0, 1], [1, 0, (-1)], [0, 1, 1], [0, 1, 1]], [], [[(-1), 0, 1, 0, 1], [1, 0, 0, 1, (-1)], [(-1), 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 141, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 69, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 36, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 65, ⟨[[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 15, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 58, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 1]], [], [[0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 76, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 1, 0, 0⟩], 78, ⟨[[0, 1, 0, (-1)], [0, 0, 1, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 1, 1]], [], [[0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 1, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 159, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 160, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, 0, (-1)⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 161, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, 0, (-1)⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 159, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, (-1), 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, 0, (-1)⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 160, ⟨[[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 0, 0], [0, 0, 1, (-1), 0], [0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, (-1), 0, 0, (-1)⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], 104, ⟨[[1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, (-1)], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0], [0, 0, 1, (-1), 0, (-1)], [0, 0, 0, 0, 1, 0]], [], [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 104, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], 162, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 163, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 104, ⟨[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0]], [], [[1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 162, ⟨[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]], [], [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], 82, ⟨[[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1], [1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0], [1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0]], [], [[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [(-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 1, 0⟩], 164, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0⟩], 165, ⟨[[1, 0], [0, 1]], [], [[1, 0], [0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0⟩], 166, ⟨[[0, 1], [1, 0]], [], [[0, 1], [1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0⟩], 167, ⟨[[1, 0, 0], [0, 0, 1], [0, 1, 0]], [], [[1, 0, 0], [0, 0, 1], [0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 1, 0⟩], 168, ⟨[[1]], [], [[1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 39, ⟨[[1, 0], [1, 1]], [], [[1, 0], [(-1), 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 38, ⟨[[1, 0, 0], [0, 1, 0], [0, 1, 1]], [], [[1, 0, 0], [0, 1, 0], [0, (-1), 1]]⟩⟩,
  ⟨[⟨0, 1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 169, ⟨[[1, 0, 1], [0, 1, 1]], [(2, [(-1), 1])], [[1, (-1), 1], [0, 0, 1], [0, 1, (-1)]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 170, ⟨[[1, 0, 0, 0], [0, 1, 0, 1], [0, 0, 1, 1]], [(2, [0, (-1), 1])], [[1, 0, 0, 0], [0, 1, (-1), 1], [0, 0, 0, 1], [0, 0, 1, (-1)]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 169, ⟨[[0, 1, 0], [1, 0, 1], [0, 1, 1]], [], [[1, 1, (-1)], [1, 0, 0], [(-1), 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], 170, ⟨[[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 1], [0, 0, 1, 1]], [], [[1, 0, 0, 0], [0, 1, 1, (-1)], [0, 1, 0, 0], [0, (-1), 0, 1]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 171, ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], [], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 103, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [], [[0, (-1), 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 106, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]], [], [[0, (-1), 0, 1, 0, 0], [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 172, ⟨[[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [], [[1, 0, 0, 0, 0, 0], [(-1), 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩], 102, ⟨[[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [1, 1, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1]], [], [[0, (-1), 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, (-1), 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 28, ⟨[[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 1, 0]], [], [[0, (-1), 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 102, ⟨[[1, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, 1, 0]], [(1, [1, 0, 0, (-1)])], [[0, 0, 0, 0, 1], [(-1), 0, 0, 1, 1], [0, 1, 0, 0, 0], [1, 0, 0, 0, (-1)], [0, 0, 1, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 102, ⟨[[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, 1, 0]], [], [[0, (-1), 0, 1, 0, 0, 0], [0, (-1), 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 110, ⟨[[1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0]], [], [[1, 0, 0, (-1)], [0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 102, ⟨[[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 1, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, 1, 0]], [], [[0, 0, 0, 1, 0, 0, (-1)], [0, (-1), 0, 0, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 102, ⟨[[1, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [1, 1, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, 1, 0]], [], [[0, 0, 0, 1, 0, 0, (-1)], [(-1), 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0], [1, 0, 0, (-1), 0, 0, 1], [0, 0, 1, 0, 0, 0, 0]]⟩⟩,
  ⟨[⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨1, 0, 1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 1, 0, 1, 0, 0⟩], 102, ⟨[[0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [1, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [1, 1, 0, 1, 0], [0, 0, 1, 0, 0], [0, 0, 0, 0, 1], [0, 1, 0, 1, 0]], [], [[0, (-1), 0, 1, 0, 0, 0, 0, 0, 0], [0, (-1), 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]⟩⟩
]


def checkRawEntry (re : RawEntry) : Bool :=
  match listGet? canonFlats re.canonId with
  | none => false
  | some ce => checkFlatWitness re.raw ce.flat re.wit

def checkRawRange (lo hi : Nat) : Bool :=
  (rawFlats.drop lo).take (hi - lo) |>.all checkRawEntry

private theorem raw_length_ok : (rawFlats.length == 366) = true := by decide
private theorem raw_chunk_0 : checkRawRange 0 64 = true := by decide
private theorem raw_chunk_1 : checkRawRange 64 128 = true := by decide
private theorem raw_chunk_2 : checkRawRange 128 192 = true := by decide
private theorem raw_chunk_3 : checkRawRange 192 256 = true := by decide
private theorem raw_chunk_4 : checkRawRange 256 320 = true := by decide
private theorem raw_chunk_5 : checkRawRange 320 366 = true := by decide

theorem all_raw_flat_closure_witnesses_valid :
    ((rawFlats.length == 366) && checkRawRange 0 64 && checkRawRange 64 128 && checkRawRange 128 192 && checkRawRange 192 256 && checkRawRange 256 320 && checkRawRange 320 366) = true := by
  simp only [raw_length_ok, raw_chunk_0, raw_chunk_1, raw_chunk_2, raw_chunk_3, raw_chunk_4, raw_chunk_5]
  rfl


/-! ## Exact Certificate Verification (`C_3b` and `Du + Q7D_chained` Cubic) -/

inductive BoundKind where
  | A | B | S | Du
  deriving Repr, DecidableEq

inductive CertRow where
  | ci (ciIdx rXZ rYZ rZ rXYZ : Nat)
  | bound (kind : BoundKind)
  | sub (rX rY rZ rXZ rYZ rXYZ : Nat)
  | mono (rX rZ rXZ : Nat)
  | cutDfz1 (subs15 : List Nat)
  | cutDfz2 (subs15 : List Nat)
  | cutEk (k : Nat) (subs15 : List Nat)
  deriving BEq, Repr

def rawOrbitId (rid : Nat) : Option Nat :=
  match listGet? rawFlats rid with
  | none => none
  | some re =>
    match listGet? canonFlats re.canonId with
    | none => none
    | some ce => some ce.orbitId

def rawCanonId (rid : Nat) : Option Nat :=
  match listGet? rawFlats rid with
  | none => none
  | some re => some re.canonId

def rawVecs (rid : Nat) : Option (List Vec7) :=
  match listGet? rawFlats rid with
  | none => none
  | some re => some re.raw

def ciDef (idx : Nat) : Option (List Vec7 × List Vec7 × List Vec7) :=
  match idx with
  | 0 => some ([⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩], [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], [⟨1, 0, 0, 0, 0, 0, 0⟩])
  | 1 => some ([⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩], [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], [⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩])
  | 2 => some ([⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], [⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩], [⟨1, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩])
  | 3 => some ([⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩], [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, (-1), 0⟩, ⟨0, 0, 0, 1, 0, 1, 0⟩], [⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩])
  | 4 => some ([⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 1, 0⟩], [⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩, ⟨0, 0, 1, 0, 0, 0, (-1)⟩, ⟨0, 0, 0, 1, 0, 0, 1⟩], [⟨0, 0, 1, 1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 1, 0, 0⟩, ⟨0, 1, 0, 0, (-1), 0, 0⟩])
  | _ => none

def checkSubs15 (subs15 : List Nat) : Bool :=
  if subs15.length != 15 then false
  else
    match listGet? subs15 0, listGet? subs15 1, listGet? subs15 3, listGet? subs15 7 with
    | some r1, some r2, some r4, some r8 =>
      match rawVecs r1, rawVecs r2, rawVecs r4, rawVecs r8 with
      | some b0, some b1, some b2, some b3 =>
        let rec go (m : Nat) (rem : List Nat) : Bool :=
          match rem with
          | [] => true
          | rid :: rest =>
            let expected :=
              (if (m &&& 1) != 0 then b0 else []) ++
              (if (m &&& 2) != 0 then b1 else []) ++
              (if (m &&& 4) != 0 then b2 else []) ++
              (if (m &&& 8) != 0 then b3 else [])
            (rawVecs rid == some expected) && go (m + 1) rest
        go 1 subs15
      | _, _, _, _ => false
    | _, _, _, _ => false

def ekCutList (k : Nat) : List (Nat × Int) :=
  let ki : Int := k
  let ell : Int := (ki * (ki + 1)) / 2 - 1
  let acc := []
  let acc := (cmiTerms 1 2 0).foldl (fun a (m, s) => addMaskInt m ((-ki) * s) a) acc
  let acc := (cmiTerms 1 2 4).foldl (fun a (m, s) => addMaskInt m ((ki + ell) * s) a) acc
  let acc := (cmiTerms 1 4 2).foldl (fun a (m, s) => addMaskInt m (ell * s) a) acc
  let acc := (cmiTerms 2 4 1).foldl (fun a (m, s) => addMaskInt m (1 * s) a) acc
  let acc := (cmiTerms 1 2 8).foldl (fun a (m, s) => addMaskInt m (ki * s) a) acc
  let acc := (cmiTerms 4 8 0).foldl (fun a (m, s) => addMaskInt m (ki * s) a) acc
  acc

def checkRowValid (allowB allowDu : Bool) (entry : Int × CertRow) : Bool :=
  let (w, row) := entry
  match row with
  | CertRow.ci idx rXZ rYZ rZ rXYZ =>
    w != 0 &&
    match ciDef idx with
    | none => false
    | some (x, y, z) =>
      rawVecs rXZ == some (x ++ z) &&
      rawVecs rYZ == some (y ++ z) &&
      rawVecs rZ == some z &&
      rawVecs rXYZ == some (x ++ y ++ z)
  | CertRow.bound kind =>
    w > 0 &&
    match kind with
    | BoundKind.A => true
    | BoundKind.S => true
    | BoundKind.B => allowB
    | BoundKind.Du => allowDu
  | CertRow.sub rX rY rZ rXZ rYZ rXYZ =>
    w > 0 &&
    match rawVecs rX, rawVecs rY, rawVecs rZ with
    | some x, some y, some z =>
      rawVecs rXZ == some (x ++ z) &&
      rawVecs rYZ == some (y ++ z) &&
      rawVecs rXYZ == some (x ++ y ++ z) &&
      rawCanonId rXZ == rawCanonId rX &&
      rawCanonId rYZ == rawCanonId rY
    | _, _, _ => false
  | CertRow.mono rX rZ rXZ =>
    w > 0 &&
    match rawVecs rX, rawVecs rZ with
    | some x, some z =>
      rawVecs rXZ == some (x ++ z) &&
      rawCanonId rXZ == rawCanonId rX
    | _, _ => false
  | CertRow.cutDfz1 subs15 => w > 0 && checkSubs15 subs15
  | CertRow.cutDfz2 subs15 => w > 0 && checkSubs15 subs15
  | CertRow.cutEk k subs15 => w > 0 && k >= 3 && checkSubs15 subs15

def checkAllCiPresent (rows : List (Int × CertRow)) : Bool :=
  let used := rows.filterMap (fun (_, r) => match r with | CertRow.ci i _ _ _ _ => some i | _ => none)
  used.length == 5 && ([0, 1, 2, 3, 4].all (fun i => used.contains i))

def addOrbit (arr : List Int) (rid : Nat) (delta : Int) : List Int :=
  match rawOrbitId rid with
  | none => arr
  | some oid => listAddAt arr oid delta

def applyRow (arr : List Int) (entry : Int × CertRow) : List Int :=
  let (w, row) := entry
  match row with
  | CertRow.ci _ rXZ rYZ rZ rXYZ =>
    let arr := addOrbit arr rXZ w
    let arr := addOrbit arr rYZ w
    let arr := addOrbit arr rZ (-w)
    addOrbit arr rXYZ (-w)
  | CertRow.bound kind =>
    match kind with
    | BoundKind.A => addOrbit arr 1 (-w)
    | BoundKind.B => addOrbit arr 2 (-w)
    | BoundKind.S => addOrbit arr 3 (-w)
    | BoundKind.Du =>
      let arr := addOrbit arr 4 (-227 * w)
      addOrbit arr 2 (144 * w)
  | CertRow.sub _ _ rZ rXZ rYZ rXYZ =>
    let arr := addOrbit arr rXZ w
    let arr := addOrbit arr rYZ w
    let arr := addOrbit arr rZ (-w)
    addOrbit arr rXYZ (-w)
  | CertRow.mono rX rZ _ =>
    let arr := addOrbit arr rX w
    addOrbit arr rZ (-w)
  | CertRow.cutDfz1 subs15 =>
    dfz1Target.foldl (fun a (m, v) =>
      match listGet? subs15 (m - 1) with
      | none => a
      | some rid => addOrbit a rid (w * v)) arr
  | CertRow.cutDfz2 subs15 =>
    dfz2Target.foldl (fun a (m, v) =>
      match listGet? subs15 (m - 1) with
      | none => a
      | some rid => addOrbit a rid (w * v)) arr
  | CertRow.cutEk k subs15 =>
    (ekCutList k).foldl (fun a (m, v) =>
      match listGet? subs15 (m - 1) with
      | none => a
      | some rid => addOrbit a rid (w * v)) arr

def boundSum (rows : List (Int × CertRow)) (k : BoundKind) : Int :=
  rows.foldl (fun acc (w, r) => match r with | CertRow.bound bk => if bk == k then acc + w else acc | _ => acc) 0

def c3bD : Int := 817816712728008
def c3bU : Int := 1489152585155648

def c3bRows : List (Int × CertRow) := [
  (20809818792, CertRow.sub 5 6 0 5 6 7),
  (36602177620120, CertRow.sub 8 9 0 8 9 10),
  (41619637584, CertRow.sub 11 12 0 11 12 13),
  (24320066880928, CertRow.sub 11 14 0 11 14 15),
  (36561009537696, CertRow.sub 11 16 0 11 16 17),
  (20809818792, CertRow.sub 11 18 0 11 18 19),
  (146496574159824, CertRow.sub 11 20 0 11 20 21),
  (20809818792, CertRow.sub 22 23 5 24 25 26),
  (6936606264, CertRow.sub 27 28 22 29 30 31),
  (27746425056, CertRow.sub 32 33 22 34 35 36),
  (6936606264, CertRow.sub 32 37 22 34 38 39),
  (6936606264, CertRow.sub 40 41 27 42 43 44),
  (11463643058448, CertRow.sub 45 46 11 47 48 49),
  (20809818792, CertRow.sub 50 51 52 53 54 55),
  (73282970111232, CertRow.sub 12 56 0 12 56 57),
  (170800907181296, CertRow.sub 12 2 0 12 2 58),
  (73282970111232, CertRow.sub 12 59 0 12 59 60),
  (36602177620120, CertRow.sub 12 20 0 12 20 61),
  (20809818792, CertRow.sub 62 63 64 65 66 67),
  (13873212528, CertRow.sub 33 28 22 35 30 68),
  (73262160292440, CertRow.sub 69 70 0 69 70 71),
  (32370829232, CertRow.sub 28 72 73 74 75 76),
  (6936606264, CertRow.sub 28 77 73 74 78 79),
  (535457202952, CertRow.sub 28 80 22 30 81 82),
  (6936606264, CertRow.sub 83 51 52 84 54 85),
  (6936606264, CertRow.sub 86 87 83 88 89 90),
  (36188328303960, CertRow.sub 91 92 93 94 95 96),
  (413849316160, CertRow.sub 91 97 93 94 98 99),
  (36397330458160, CertRow.sub 100 72 73 101 75 102),
  (13873212528, CertRow.sub 103 104 100 105 106 107),
  (73262160292440, CertRow.sub 108 109 110 111 112 113),
  (50868445936, CertRow.sub 72 114 115 116 117 118),
  (20809818792, CertRow.sub 72 119 120 121 122 123),
  (6936606264, CertRow.sub 124 125 40 126 127 128),
  (41619637584, CertRow.sub 129 20 0 129 20 130),
  (20809818792, CertRow.sub 131 132 133 134 135 136),
  (6936606264, CertRow.sub 137 138 139 140 141 142),
  (23787373435224, CertRow.sub 143 144 145 146 147 148),
  (13873212528, CertRow.sub 149 150 151 152 153 154),
  (6936606264, CertRow.sub 149 155 156 157 158 159),
  (20809818792, CertRow.sub 160 161 162 163 164 165),
  (53180648024, CertRow.sub 160 166 167 168 169 170),
  (27746425056, CertRow.sub 171 172 173 174 175 176),
  (72738264099928, CertRow.sub 177 178 179 180 181 182),
  (11271985179, CertRow.sub 183 184 185 186 187 188),
  (496149767456, CertRow.sub 189 190 70 191 192 193),
  (535457202952, CertRow.sub 194 195 196 197 198 199),
  (20809818792, CertRow.sub 200 201 18 202 203 204),
  (2312202088, CertRow.cutEk 3 [205, 206, 207, 51, 208, 209, 210, 50, 211, 212, 213, 214, 215, 216, 217]),
  (15733859456, CertRow.cutEk 38 [11, 1, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230]),
  (867075783, CertRow.cutEk 3 [185, 41, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243]),
  (151666513936, CertRow.sub 115 244 11 245 246 247),
  (20809818792, CertRow.sub 248 249 250 251 252 253),
  (12677010883488, CertRow.sub 254 255 14 256 257 258),
  (100798068000, CertRow.sub 72 97 115 116 259 260),
  (25434222968, CertRow.sub 261 167 32 262 263 264),
  (23720319574672, CertRow.sub 265 171 266 267 268 269),
  (507710777896, CertRow.sub 92 166 97 270 271 272),
  (6936606264, CertRow.sub 160 273 97 274 275 276),
  (75833256968, CertRow.cutDfz1 [244, 46, 277, 278, 279, 280, 281, 219, 282, 283, 284, 285, 286, 287, 288]),
  (6723120, CertRow.cutEk 1113 [244, 289, 290, 291, 292, 293, 294, 133, 295, 296, 297, 298, 299, 300, 301]),
  (11133656, CertRow.cutEk 1197 [244, 289, 290, 291, 292, 293, 294, 133, 295, 296, 297, 298, 299, 300, 301]),
  (-378480517409400, CertRow.ci 0 302 303 1 304),
  (-170800907181296, CertRow.ci 1 305 306 307 308),
  (-73195106431888, CertRow.ci 2 309 310 311 312),
  (-602511063504, CertRow.ci 3 313 314 315 316),
  (-20809818792, CertRow.ci 4 317 318 319 320),
  (561450724696288, CertRow.bound BoundKind.A),
  (561413729462880, CertRow.bound BoundKind.B),
  (366288130996480, CertRow.bound BoundKind.S)
]

def c3bResiduals : List Int :=
  let init := listReplicateInt orbitReps.length (0 : Int)
  let withRows := c3bRows.foldl applyRow init
  addOrbit withRows 4 c3bD

theorem c3b_rows_signs_ci_bounds_valid :
    (c3bRows.all (checkRowValid true false) &&
     checkAllCiPresent c3bRows &&
     (rawVecs 0 == some []) &&
     (rawVecs 1 == some [⟨1, 0, 0, 0, 0, 0, 0⟩]) &&
     (rawVecs 2 == some [⟨0, 1, 0, 0, 0, 0, 0⟩]) &&
     (rawVecs 3 == some [⟨1, 1, 0, 0, 0, 0, 0⟩]) &&
     (rawVecs 4 == some [⟨1, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0, 0⟩]) &&
     (boundSum c3bRows BoundKind.A + boundSum c3bRows BoundKind.B + boundSum c3bRows BoundKind.S == c3bU)) = true := by
  decide

theorem c3b_empty_residual :
    (listGet? orbitReps 0 == some []) &&
    (listGet? c3bResiduals 0 == some (-671335872427640)) = true := by
  decide

def allZeroFrom1 (xs : List Int) : Bool :=
  match xs with
  | [] => true
  | _ :: rest => rest.all (fun v => v == 0)

theorem c3b_zero_residuals_nonempty :
    allZeroFrom1 c3bResiduals = true := by
  decide

theorem c3b_symmetrization_exact :
    let wA := boundSum c3bRows BoundKind.A
    let wB := boundSum c3bRows BoundKind.B
    let wS := boundSum c3bRows BoundKind.S
    let g : Int := 112
    (2 * c3bD == g * 14603869870143) &&
    (wA + wB == g * 10025575483564) &&
    (2 * wS == g * 6540859482080) &&
    (c3bU * 339624880701 == 618418847656 * c3bD) = true := by
  decide

theorem c3b_strictly_beats_pantano :
    (618418847656 * 125937880980544 < 229318770171013 * 339624880701) = true := by
  decide

def cubD : Int := 3058288222784591
def cubU : Int := 10599936712907272

def cubRows : List (Int × CertRow) := [
  (182022672810, CertRow.sub 5 6 0 5 6 7),
  (254602580735184, CertRow.sub 8 9 0 8 9 10),
  (364045345620, CertRow.sub 11 12 0 11 12 13),
  (169043802326927, CertRow.sub 11 14 0 11 14 15),
  (254242024602951, CertRow.sub 11 16 0 11 16 17),
  (182022672810, CertRow.sub 11 18 0 11 18 19),
  (1019211222701100, CertRow.sub 11 20 0 11 20 21),
  (48539379416, CertRow.sub 27 28 22 29 30 31),
  (48539379416, CertRow.sub 115 91 93 321 94 322),
  (266966586788, CertRow.sub 32 33 22 34 35 36),
  (66741646697, CertRow.sub 32 37 22 34 38 39),
  (48539379416, CertRow.sub 40 41 27 42 43 44),
  (78441947893144, CertRow.sub 45 46 11 47 48 49),
  (194157517664, CertRow.sub 50 51 52 53 54 55),
  (509921117316754, CertRow.sub 12 56 0 12 56 57),
  (1188106828680739, CertRow.sub 12 2 0 12 2 58),
  (509921117316754, CertRow.sub 12 59 0 12 59 60),
  (254602580735184, CertRow.sub 12 20 0 12 20 61),
  (182022672810, CertRow.sub 62 63 64 65 66 67),
  (97078758832, CertRow.sub 33 28 22 35 30 68),
  (509739094643944, CertRow.sub 69 70 0 69 70 71),
  (273034009215, CertRow.sub 28 72 73 74 75 76),
  (66741646697, CertRow.sub 28 77 73 74 78 79),
  (4451957841067, CertRow.sub 28 80 22 30 81 82),
  (48539379416, CertRow.sub 83 51 52 84 54 85),
  (48539379416, CertRow.sub 86 87 83 88 89 90),
  (254117186941024, CertRow.sub 91 92 93 94 95 96),
  (254147524053159, CertRow.sub 100 72 73 101 75 102),
  (97078758832, CertRow.sub 103 104 100 105 106 107),
  (509739094643944, CertRow.sub 108 109 110 111 112 113),
  (182022672810, CertRow.sub 72 119 120 121 122 123),
  (48539379416, CertRow.sub 124 125 40 126 127 128),
  (1315326686212, CertRow.sub 265 92 323 324 325 326),
  (364045345620, CertRow.sub 129 20 0 129 20 130),
  (182022672810, CertRow.sub 131 132 133 134 135 136),
  (48539379416, CertRow.sub 137 138 139 140 141 142),
  (164382973914302, CertRow.sub 143 144 145 146 147 148),
  (115281026113, CertRow.sub 149 150 151 152 153 154),
  (66741646697, CertRow.sub 149 155 156 157 158 159),
  (218427207372, CertRow.sub 160 161 162 163 164 165),
  (455056682025, CertRow.sub 160 166 167 168 169 170),
  (266966586788, CertRow.sub 171 172 173 174 175 176),
  (505165788354337, CertRow.sub 177 178 179 180 181 182),
  (78876491551, CertRow.sub 183 184 185 186 187 188),
  (4306339702819, CertRow.sub 189 190 70 191 192 193),
  (230562052226, CertRow.sub 194 195 196 197 198 199),
  (182022672810, CertRow.sub 200 201 18 202 203 204),
  (6067422427, CertRow.cutEk 3 [185, 41, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243]),
  (194157517664, CertRow.sub 248 249 250 251 252 253),
  (89019561160783, CertRow.sub 254 255 14 256 257 258),
  (182022672810, CertRow.sub 28 23 5 327 25 328),
  (436854414744, CertRow.sub 91 114 93 94 329 330),
  (48539379416, CertRow.sub 72 97 115 116 259 260),
  (224494629799, CertRow.sub 261 167 32 262 263 264),
  (163812636206164, CertRow.sub 265 171 266 267 268 269),
  (48539379416, CertRow.sub 160 273 97 274 275 276),
  (18202267281, CertRow.sub 331 332 333 334 335 336),
  (4403418461651, CertRow.sub 337 338 339 340 341 342),
  (172466036996, CertRow.cutEk 30 [1, 11, 46, 343, 344, 345, 346, 347, 145, 348, 349, 350, 351, 352, 353]),
  (36404534562, CertRow.cutDfz2 [32, 354, 355, 80, 356, 357, 358, 219, 359, 360, 361, 362, 363, 364, 365]),
  (657663343106, CertRow.cutDfz1 [244, 46, 277, 278, 279, 280, 281, 219, 282, 283, 284, 285, 286, 287, 288]),
  (42751830, CertRow.cutEk 881 [244, 289, 290, 291, 292, 293, 294, 133, 295, 296, 297, 298, 299, 300, 301]),
  (153736220, CertRow.cutEk 939 [244, 289, 290, 291, 292, 293, 294, 133, 295, 296, 297, 298, 299, 300, 301]),
  (-2631902306711095, CertRow.ci 0 302 303 1 304),
  (-1188106828680739, CertRow.ci 1 305 306 307 308),
  (-509168756935806, CertRow.ci 2 309 310 311 312),
  (-837304294926, CertRow.ci 3 313 314 315 316),
  (-4549036599899, CertRow.ci 4 317 318 319 320),
  (3905958807044459, CertRow.bound BoundKind.A),
  (2548444130691173, CertRow.bound BoundKind.S),
  (15353828796932, CertRow.bound BoundKind.Du)
]

def cubResiduals : List Int :=
  let init := listReplicateInt orbitReps.length (0 : Int)
  let withRows := cubRows.foldl applyRow init
  let withJ := addOrbit withRows 4 (3 * cubD)
  addOrbit withJ 2 (-2 * cubD)

theorem cubic_rows_signs_ci_bounds_valid :
    (cubRows.all (checkRowValid false true) &&
     checkAllCiPresent cubRows &&
     (boundSum cubRows BoundKind.A + boundSum cubRows BoundKind.S + 270 * boundSum cubRows BoundKind.Du == cubU)) = true := by
  decide

theorem cubic_zero_residuals_nonempty :
    (allZeroFrom1 cubResiduals && (listGet? cubResiduals 0 == some (-4670482505096397))) = true := by
  decide

theorem cubic_bounds_and_strictly_beats_du_pantano :
    (cubU * 105458214578779 == 365515059065768 * cubD) &&
    (365515059065768 * 745430803455218 < 2583644635481647 * 105458214578779) = true := by
  decide

end C3bPalomar

