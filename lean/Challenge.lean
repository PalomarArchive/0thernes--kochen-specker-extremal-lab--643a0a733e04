/-
Kochen-Specker Extremal Lab — Standalone Zero-Import Challenge File (`lake comparator`).

Self-contained with zero local project imports so it compiles cleanly in Palomar's
isolated canonical-challenge sandbox (`lean -o Challenge.olean Challenge.lean`).
Contains ONLY the pure mathematical definitions from `KS.Basic` and `KS.Spec`
transitively referenced by the 7 comparator target statements, verbatim under
their exact original namespaces and names.

Every `sorry` in this file is intentional — checked against sorry-free `Solution.lean` by:
    lake comparator --config comparator.json --paranoid
-/

module

@[expose] public section

namespace KS

/-- The orthogonality structure of a finite pool of rays.
`adj[i]` is the mask of the rays orthogonal to ray `i`; `bases` lists the
masks of the bases (maximal sets of mutually orthogonal rays, `d` rays each). -/
structure Pool where
  n : Nat
  adj : List Nat
  bases : List Nat

def Pool.adjOf (P : Pool) (i : Nat) : Nat := P.adj.getD i 0

/-- Number of rays (among rays `0 .. n-1`) in the set `m`. -/
def card (n m : Nat) : Nat := (List.range n).countP (fun i => m.testBit i)

/-- `a ⊆ b` for masks, as a computation. -/
def subMask (a b : Nat) : Bool := a &&& b == a

/-- `a ⊆ b` for masks, as a proposition. -/
def Sub (a b : Nat) : Prop := ∀ i, a.testBit i = true → b.testBit i = true

/-- `c` is a valid Kochen–Specker colouring of the ray set `T`:
the rays of value 1 form the set `c`, a subset of `T`;
no two orthogonal rays both have value 1;
every basis contained in `T` has a ray of value 1. -/
def IsColoring (P : Pool) (T c : Nat) : Prop :=
  Sub c T ∧
  (∀ i j, c.testBit i = true → c.testBit j = true → (P.adjOf i).testBit j = false) ∧
  (∀ b, b ∈ P.bases → Sub b T → ∃ i, b.testBit i = true ∧ c.testBit i = true)

/-- `I` is a set of pairwise non-orthogonal rays. -/
def indep (P : Pool) (I : Nat) : Bool :=
  (List.range P.n).all (fun i => !I.testBit i || (P.adjOf i &&& I == 0))

/-- Dot product of two integer vectors. -/
def dot (u v : List Int) : Int := (List.zipWith (· * ·) u v).foldl (· + ·) 0

/-- Direct Boolean checker that `c` is a valid Kochen–Specker 0/1 colouring of `T` in pool `P`. -/
def isColoringBool (P : Pool) (T c : Nat) : Bool :=
  subMask c T && indep P c &&
  P.bases.all (fun b => !subMask b T || (b &&& c != 0))

/-- The integers `-H, -H+1, …, H` in increasing order. -/
def intRange (H : Nat) : List Int :=
  (List.range (2 * H + 1)).map (fun (k : Nat) => (k : Int) - (H : Int))

/-- All vectors of length `d` with entries in `-H..H`, in lexicographic order
(first entry most significant, entries compared as integers). -/
def boxVectors : Nat → Nat → List (List Int)
  | 0, _ => [[]]
  | d + 1, H => (intRange H).flatMap (fun a => (boxVectors d H).map (fun v => a :: v))

/-- The gcd of the absolute values of the entries (0 for the zero vector). -/
def gcdList (v : List Int) : Nat := v.foldr (fun a g => Nat.gcd a.natAbs g) 0

/-- The first non-zero entry is positive (false for the zero vector). -/
def normalised : List Int → Bool
  | [] => false
  | a :: v => if a = 0 then normalised v else decide (0 < a)

/-- The pool B(d,H): the primitive vectors of max-norm at most `H` whose first
non-zero entry is positive.  Every ray of Z^d with a representative of
max-norm at most `H` has exactly one representative in this list. -/
def boxRays (d H : Nat) : List (List Int) :=
  (boxVectors d H).filter (fun v => normalised v && gcdList v == 1)

/-- The set `T` of rays (bit mask of positions in the list `rays`) has a
Kochen–Specker colouring: there is a set `c ⊆ T` (the rays of value 1) such
that no two distinct rays of `c` are orthogonal, and every basis inside `T`
(an increasing list of `d` positions of pairwise orthogonal rays, all in `T`)
contains a ray of `c`. -/
def VColorable (rays : List (List Int)) (d : Nat) (T : Nat) : Prop :=
  ∃ c : Nat, Sub c T ∧
    (∀ i j, c.testBit i = true → c.testBit j = true → i ≠ j →
        dot (rays.getD i []) (rays.getD j []) ≠ 0) ∧
    (∀ L : List Nat, L.length = d →
        L.Pairwise (fun i j => i < j ∧ dot (rays.getD i []) (rays.getD j []) = 0) →
        (∀ i, i ∈ L → T.testBit i = true) → ∃ i, i ∈ L ∧ c.testBit i = true)

end KS

namespace KS.ComparatorTarget

/-- Target 1: Minimum Kochen-Specker set size in B(3,2) (49 rays) is exactly 31. -/
theorem target_box3h2_minimum_31 :
    (∃ T, T < 2 ^ 49 ∧ KS.card 49 T = 31 ∧ ¬ KS.VColorable (KS.boxRays 3 2) 3 T) ∧
    (∀ T, T < 2 ^ 49 → KS.card 49 T ≤ 30 → KS.VColorable (KS.boxRays 3 2) 3 T) := by
  sorry

/-- Target 2: Minimum Kochen-Specker set size in B(4,1) (40 rays) is exactly 18. -/
theorem target_box4h1_minimum_18 :
    (∃ T, T < 2 ^ 40 ∧ KS.card 40 T = 18 ∧ ¬ KS.VColorable (KS.boxRays 4 1) 4 T) ∧
    (∀ T, T < 2 ^ 40 → KS.card 40 T ≤ 17 → KS.VColorable (KS.boxRays 4 1) 4 T) := by
  sorry

/-- Target 3 (Basis-bearing non-vacuity): B(3,2) contains a concrete 30-ray colourable subset
that contains a complete 3-ray orthogonal basis (exercising the basis condition directly). -/
theorem target_box3h2_nonvacuous_30 :
    ∃ T, T < 2 ^ 49 ∧ KS.card 49 T = 30 ∧
      (∃ L : List Nat, L.length = 3 ∧
        L.Pairwise (fun i j => i < j ∧
          KS.dot ((KS.boxRays 3 2).getD i []) ((KS.boxRays 3 2).getD j []) = 0) ∧
        ∀ i, i ∈ L → T.testBit i = true) ∧
      KS.VColorable (KS.boxRays 3 2) 3 T := by
  sorry

/-- Target 4 (Basis-bearing non-vacuity): B(4,1) contains a concrete 17-ray colourable subset
that contains a complete 4-ray orthogonal basis (exercising the basis condition directly). -/
theorem target_box4h1_nonvacuous_17 :
    ∃ T, T < 2 ^ 40 ∧ KS.card 40 T = 17 ∧
      (∃ L : List Nat, L.length = 4 ∧
        L.Pairwise (fun i j => i < j ∧
          KS.dot ((KS.boxRays 4 1).getD i []) ((KS.boxRays 4 1).getD j []) = 0) ∧
        ∀ i, i ∈ L → T.testBit i = true) ∧
      KS.VColorable (KS.boxRays 4 1) 4 T := by
  sorry

/-- Target 5 (Kernel-proved false-variant refutation): the bound 31 in B(3,2) cannot be lowered to 30. -/
theorem target_box3h2_refute_30 :
    ¬ (∃ T, T < 2 ^ 49 ∧ KS.card 49 T = 30 ∧ ¬ KS.VColorable (KS.boxRays 3 2) 3 T) := by
  sorry

/-- Target 6 (Kernel-proved false-variant refutation): the bound 18 in B(4,1) cannot be lowered to 17. -/
theorem target_box4h1_refute_17 :
    ¬ (∃ T, T < 2 ^ 40 ∧ KS.card 40 T = 17 ∧ ¬ KS.VColorable (KS.boxRays 4 1) 4 T) := by
  sorry

/-- Target 7 (Soundness and completeness of the direct Boolean colouring checker):
for any finite pool `P` and ray set `T < 2 ^ P.n`, `isColoringBool P T c = true ↔ IsColoring P T c`. -/
theorem target_isColoringBool_iff (P : KS.Pool) (T c : Nat) (hT : T < 2 ^ P.n) :
    KS.isColoringBool P T c = true ↔ KS.IsColoring P T c := by
  sorry

end KS.ComparatorTarget
