import Mathlib

def ProjectiveSidonEnumeration.solutionPairs {K : Type*} [Field K] [DecidableEq K]
    (W : Finset K) (a b c : K) : Finset (Finset K) :=
  (W.powersetCard 2).filter fun pair =>
    0 < ((pair.product pair).filter fun uv =>
      uv.1 ≠ uv.2 ∧ a * uv.1 * uv.2 + b * (uv.1 + uv.2) + c = 0).card

def ProjectiveSidonEnumeration.IsProjectiveSidon {K : Type*} [Field K] [DecidableEq K]
    (h : ℕ) (A : Finset K) : Prop :=
  ∀ a b c : K, b ^ 2 - a * c ≠ 0 →
    (ProjectiveSidonEnumeration.solutionPairs A a b c).card ≤ h

def ProjectiveSidonEnumeration.admissibleReps (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Finset (K × K × K) :=
  let affine : Finset (K × K × K) :=
    ((Finset.univ : Finset K).product (Finset.univ : Finset K)).image
      (fun bc => ((1 : K), bc.1, bc.2))
  (affine.filter fun abc => abc.2.1 ^ 2 - abc.1 * abc.2.2 ≠ 0) ∪
    (Finset.univ.image fun c : K => ((0 : K), 1, c))

def ProjectiveSidonEnumeration.forbiddenSets {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : Finset K) (h : ℕ) : Finset (Finset K) :=
  (ProjectiveSidonEnumeration.admissibleReps K).biUnion fun abc =>
    ((ProjectiveSidonEnumeration.solutionPairs W abc.1 abc.2.1 abc.2.2).powersetCard (h + 1)).image
      fun pairs => pairs.biUnion fun pair => pair

def ProjectiveSidonEnumeration.admissibleCount {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : Finset K) (h k : ℕ) : ℤ :=
  (ProjectiveSidonEnumeration.forbiddenSets W h).powerset.sum fun J =>
    let U := J.biUnion fun E => E
    if U.card ≤ k then
      (-1 : ℤ) ^ J.card * (Nat.choose (W.card - U.card) (k - U.card) : ℤ)
    else 0

def ProjectiveSidonEnumeration.maximumSize (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (h : ℕ) : ℕ :=
  let W : Finset K := Finset.univ
  ((Finset.range (W.card + 1)).filter
    fun k => 0 < ProjectiveSidonEnumeration.admissibleCount W h k).sup id

/-- Statement draft for the exact enumeration formula and witness recovery. -/
def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (h : ℕ), 1 ≤ h →
      let W₀ : Finset K := Finset.univ
      let m := ProjectiveSidonEnumeration.maximumSize K h
      (∀ (W E : Finset K),
        E ∈ ProjectiveSidonEnumeration.forbiddenSets W h → E.card = 2 * (h + 1)) ∧
      (∀ (W A : Finset K), A ⊆ W →
        (ProjectiveSidonEnumeration.IsProjectiveSidon h A ↔
          ∀ E ∈ ProjectiveSidonEnumeration.forbiddenSets W h, ¬ (E ⊆ A))) ∧
      (∀ (W : Finset K) (k : ℕ),
        ProjectiveSidonEnumeration.admissibleCount W h k =
          (↑(((W.powersetCard k).filter (ProjectiveSidonEnumeration.IsProjectiveSidon h)).card) : ℤ)) ∧
      (0 < ProjectiveSidonEnumeration.admissibleCount W₀ h m) ∧
      (∀ (W : Finset K) (k : ℕ),
        0 < ProjectiveSidonEnumeration.admissibleCount W h k →
        k < W.card →
          ∃ x ∈ W, 0 < ProjectiveSidonEnumeration.admissibleCount (W.erase x) h k) ∧
      (∀ (W : Finset K) (k : ℕ),
        0 < ProjectiveSidonEnumeration.admissibleCount W h k →
        W.card = k → ProjectiveSidonEnumeration.IsProjectiveSidon h W) ∧
      (∃ A : Finset K, ProjectiveSidonEnumeration.IsProjectiveSidon h A ∧ A.card = m) ∧
      (∀ A : Finset K,
        ProjectiveSidonEnumeration.IsProjectiveSidon h A → A.card ≤ m) ∧
      (∀ (L : Type) [Field L] [Fintype L] [DecidableEq L],
        Fintype.card L = Fintype.card K →
          ProjectiveSidonEnumeration.maximumSize L h = m)
