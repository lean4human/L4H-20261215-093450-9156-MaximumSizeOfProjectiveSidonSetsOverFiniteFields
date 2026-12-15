import Target

open ProjectiveSidonEnumeration

theorem e9156_mem {K : Type*} [Field K] [DecidableEq K] {W : Finset K} {a b c : K}
    {p : Finset K} :
    p ∈ solutionPairs W a b c ↔
      ∃ u v, u ∈ W ∧ v ∈ W ∧ u ≠ v ∧ a * u * v + b * (u + v) + c = 0 ∧ p = {u, v} := by
  unfold solutionPairs
  rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_pos]
  constructor
  · rintro ⟨⟨hpW, hp2⟩, ⟨⟨u, v⟩, huv⟩⟩
    rw [Finset.mem_filter] at huv
    obtain ⟨hmem, hne, heq⟩ := huv
    have hmem' : (u, v) ∈ p ×ˢ p := hmem
    rw [Finset.mem_product] at hmem'
    obtain ⟨hu, hv⟩ := hmem'
    refine ⟨u, v, hpW hu, hpW hv, hne, heq, ?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx] <;> assumption
    · exact le_of_eq (by rw [hp2, Finset.card_pair hne])
  · rintro ⟨u, v, hu, hv, hne, heq, rfl⟩
    refine ⟨⟨?_, Finset.card_pair hne⟩, ⟨(u, v), ?_⟩⟩
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx] <;> assumption
    · rw [Finset.mem_filter]
      refine ⟨?_, hne, heq⟩
      show (u, v) ∈ ({u, v} : Finset K) ×ˢ ({u, v} : Finset K)
      rw [Finset.mem_product]
      exact ⟨by simp, by simp⟩

theorem e9156_ne {K : Type*} [Field K] {a b c u v : K} (hd : b ^ 2 - a * c ≠ 0)
    (he : a * u * v + b * (u + v) + c = 0) : a * u + b ≠ 0 := by
  intro h0
  apply hd
  have h1 : b * u + c = 0 := by
    have h2 : a * u * v + b * (u + v) + c = (a * u + b) * v + (b * u + c) := by ring
    rw [h2, h0, zero_mul, zero_add] at he
    exact he
  linear_combination (-a) * h1 + b * h0

theorem e9156_uniq {K : Type*} [Field K] {a b c u v w : K} (hd : b ^ 2 - a * c ≠ 0)
    (hv : a * u * v + b * (u + v) + c = 0) (hw : a * u * w + b * (u + w) + c = 0) :
    v = w := by
  have hne := e9156_ne hd hv
  have h0 : (a * u + b) * (v - w) = 0 := by linear_combination hv - hw
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hne
  · exact sub_eq_zero.mp h

theorem e9156_disj {K : Type*} [Field K] [DecidableEq K] {W : Finset K} {a b c : K}
    (hd : b ^ 2 - a * c ≠ 0) {p q : Finset K} (hp : p ∈ solutionPairs W a b c)
    (hq : q ∈ solutionPairs W a b c) (hpq : p ≠ q) : Disjoint p q := by
  rw [Finset.disjoint_left]
  intro x hxp hxq
  apply hpq
  obtain ⟨u, v, -, -, huv, he, rfl⟩ := e9156_mem.mp hp
  obtain ⟨u', v', -, -, huv', he', rfl⟩ := e9156_mem.mp hq
  have key : ∀ {s t y z : K}, a * s * t + b * (s + t) + c = 0 →
      a * y * z + b * (y + z) + c = 0 → s = y → ({s, t} : Finset K) = {y, z} := by
    intro s t y z hst hyz hsy
    subst hsy
    rw [e9156_uniq hd hst hyz]
  have sym : ∀ {s t : K}, a * s * t + b * (s + t) + c = 0 →
      a * t * s + b * (t + s) + c = 0 := by
    intro s t h
    linear_combination h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxp hxq
  rcases hxp with h1 | h1 <;> rcases hxq with h2 | h2
  · exact key he he' (h1.symm.trans h2)
  · rw [Finset.pair_comm u' v']
    exact key he (sym he') (h1.symm.trans h2)
  · rw [Finset.pair_comm u v]
    exact key (sym he) he' (h1.symm.trans h2)
  · rw [Finset.pair_comm u v, Finset.pair_comm u' v']
    exact key (sym he) (sym he') (h1.symm.trans h2)

theorem e9156_reps {K : Type*} [Field K] [Fintype K] [DecidableEq K] {r : K × K × K}
    (hr : r ∈ admissibleReps K) : r.2.1 ^ 2 - r.1 * r.2.2 ≠ 0 := by
  simp only [admissibleReps, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hr
  rcases hr with ⟨-, h⟩ | ⟨c, -, rfl⟩
  · exact h
  · simp

theorem e9156_card {K : Type*} [Field K] [Fintype K] [DecidableEq K] {W : Finset K} {h : ℕ}
    {E : Finset K} (hE : E ∈ forbiddenSets W h) : E.card = 2 * (h + 1) := by
  unfold forbiddenSets at hE
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard] at hE
  obtain ⟨r, hr, P, ⟨hPs, hPc⟩, rfl⟩ := hE
  have hd := e9156_reps hr
  rw [Finset.card_biUnion]
  · have h2 : ∀ p ∈ P, p.card = 2 := by
      intro p hp
      obtain ⟨u, v, -, -, huv, -, rfl⟩ := e9156_mem.mp (hPs hp)
      exact Finset.card_pair huv
    rw [Finset.sum_const_nat h2, hPc, mul_comm]
  · intro p hp q hq hpq
    exact e9156_disj hd (hPs hp) (hPs hq) hpq

theorem e9156_norm {K : Type*} [Field K] [Fintype K] [DecidableEq K] (a b c : K)
    (hd : b ^ 2 - a * c ≠ 0) : ∃ r ∈ admissibleReps K, ∀ u v : K,
      (a * u * v + b * (u + v) + c = 0 ↔ r.1 * u * v + r.2.1 * (u + v) + r.2.2 = 0) := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by
      intro hb
      apply hd
      rw [hb]
      ring
    refine ⟨(0, 1, c / b), ?_, fun u v => ?_⟩
    · simp only [admissibleReps]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c / b, Finset.mem_univ _, rfl⟩)
    · have hc : b * (c / b) = c := by field_simp
      have h3 : 0 * u * v + b * (u + v) + c = b * (0 * u * v + 1 * (u + v) + c / b) := by
        linear_combination (-1 : K) * hc
      rw [h3, mul_eq_zero, or_iff_right hb]
  · have hb' : a * (b / a) = b := by field_simp
    have hc' : a * (c / a) = c := by field_simp
    refine ⟨(1, b / a, c / a), ?_, fun u v => ?_⟩
    · simp only [admissibleReps]
      apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(b / a, c / a),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, ?_⟩
      have h4 : (b / a) ^ 2 - 1 * (c / a) = (b ^ 2 - a * c) / a ^ 2 := by
        field_simp
      show (b / a) ^ 2 - 1 * (c / a) ≠ 0
      rw [h4]
      exact div_ne_zero hd (pow_ne_zero 2 ha)
    · have h3 : a * u * v + b * (u + v) + c = a * (1 * u * v + b / a * (u + v) + c / a) := by
        linear_combination (-(u + v)) * hb' + (-1 : K) * hc'
      rw [h3, mul_eq_zero, or_iff_right ha]

theorem e9156_sub {K : Type*} [Field K] [DecidableEq K] {A W : Finset K} (hAW : A ⊆ W)
    {a b c : K} {p : Finset K} :
    p ∈ solutionPairs A a b c ↔ p ∈ solutionPairs W a b c ∧ p ⊆ A := by
  rw [e9156_mem, e9156_mem]
  constructor
  · rintro ⟨u, v, hu, hv, hne, he, rfl⟩
    refine ⟨⟨u, v, hAW hu, hAW hv, hne, he, rfl⟩, ?_⟩
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx <;> rw [hx] <;> assumption
  · rintro ⟨⟨u, v, -, -, hne, he, rfl⟩, hp⟩
    exact ⟨u, v, hp (by simp), hp (by simp), hne, he, rfl⟩

theorem e9156_sidon {K : Type*} [Field K] [Fintype K] [DecidableEq K] {W A : Finset K}
    {h : ℕ} (hAW : A ⊆ W) :
    IsProjectiveSidon h A ↔ ∀ E ∈ forbiddenSets W h, ¬ E ⊆ A := by
  constructor
  · intro hS E hE hEA
    unfold forbiddenSets at hE
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard] at hE
    obtain ⟨r, hr, P, ⟨hPs, hPc⟩, rfl⟩ := hE
    have hsub : P ⊆ solutionPairs A r.1 r.2.1 r.2.2 := by
      intro p hp
      rw [e9156_sub hAW]
      exact ⟨hPs hp, fun x hx => hEA (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)⟩
    have := (Finset.card_le_card hsub).trans (hS _ _ _ (e9156_reps hr))
    omega
  · intro hF a b c hd
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr, hiff⟩ := e9156_norm a b c hd
    have heq : solutionPairs A a b c = solutionPairs A r.1 r.2.1 r.2.2 := by
      ext p
      rw [e9156_mem, e9156_mem]
      constructor
      · rintro ⟨u, v, hu, hv, hne, he, rfl⟩
        exact ⟨u, v, hu, hv, hne, (hiff u v).mp he, rfl⟩
      · rintro ⟨u, v, hu, hv, hne, he, rfl⟩
        exact ⟨u, v, hu, hv, hne, (hiff u v).mpr he, rfl⟩
    rw [heq] at hlt
    obtain ⟨P, hPs, hPc⟩ := Finset.exists_subset_card_eq (show h + 1 ≤ _ from hlt)
    apply hF (P.biUnion fun pair => pair)
    · unfold forbiddenSets
      rw [Finset.mem_biUnion]
      refine ⟨r, hr, Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨?_, hPc⟩, rfl⟩⟩
      intro p hp
      exact ((e9156_sub hAW).mp (hPs hp)).1
    · intro x hx
      obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
      exact ((e9156_sub hAW).mp (hPs hp)).2 hxp

theorem e9156_count {K : Type*} [DecidableEq K] {W U : Finset K} (hU : U ⊆ W) (k : ℕ) :
    ((W.powersetCard k).filter (fun S => U ⊆ S)).card =
      if U.card ≤ k then Nat.choose (W.card - U.card) (k - U.card) else 0 := by
  split_ifs with hk
  · rw [← Finset.card_sdiff_of_subset hU, ← Finset.card_powersetCard]
    apply Finset.card_nbij' (fun S => S \ U) (fun T => T ∪ U)
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq,
        Finset.mem_coe] at hS ⊢
      obtain ⟨⟨hSW, hSk⟩, hUS⟩ := hS
      exact ⟨Finset.sdiff_subset_sdiff hSW le_rfl, by
        rw [Finset.card_sdiff_of_subset hUS, hSk]⟩
    · intro T hT
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq,
        Finset.mem_coe] at hT ⊢
      obtain ⟨hTW, hTk⟩ := hT
      have hdis : Disjoint T U := by
        rw [Finset.disjoint_left]
        intro x hx hxU
        exact (Finset.mem_sdiff.mp (hTW hx)).2 hxU
      refine ⟨⟨Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp (hTW hx)).1) hU, ?_⟩,
        Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdis, hTk]
      omega
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq,
        Finset.mem_coe] at hS
      exact Finset.sdiff_union_of_subset hS.2
    · intro T hT
      simp only [Finset.mem_powersetCard, Finset.mem_coe] at hT
      have hdis : Disjoint T U := by
        rw [Finset.disjoint_left]
        intro x hx hxU
        exact (Finset.mem_sdiff.mp (hT.1 hx)).2 hxU
      exact Finset.union_sdiff_cancel_right hdis
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    have := Finset.card_le_card hS.2
    omega

theorem e9156_adm {K : Type*} [Field K] [Fintype K] [DecidableEq K] (W : Finset K) (h k : ℕ)
    [DecidablePred (IsProjectiveSidon (K := K) h)] :
    admissibleCount W h k = (((W.powersetCard k).filter (IsProjectiveSidon h)).card : ℤ) := by
  have hFW : ∀ E ∈ forbiddenSets W h, E ⊆ W := by
    intro E hE
    unfold forbiddenSets at hE
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard] at hE
    obtain ⟨r, -, P, ⟨hPs, -⟩, rfl⟩ := hE
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨u, v, hu, hv, -, -, rfl⟩ := e9156_mem.mp (hPs hp)
    rw [Finset.mem_insert, Finset.mem_singleton] at hxp
    rcases hxp with hxp | hxp <;> rw [hxp] <;> assumption
  have hterm : ∀ J ∈ (forbiddenSets W h).powerset,
      (if (J.biUnion fun E => E).card ≤ k then
        (-1 : ℤ) ^ J.card * (Nat.choose (W.card - (J.biUnion fun E => E).card)
          (k - (J.biUnion fun E => E).card) : ℤ) else 0)
        = ∑ S ∈ W.powersetCard k,
            if (J.biUnion fun E => E) ⊆ S then (-1 : ℤ) ^ J.card else 0 := by
    intro J hJ
    have hUW : (J.biUnion fun E => E) ⊆ W := by
      apply Finset.biUnion_subset.mpr
      intro E hE
      exact hFW E (Finset.mem_powerset.mp hJ hE)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, e9156_count hUW k]
    split_ifs <;> simp [mul_comm]
  have hinner : ∀ S ∈ W.powersetCard k,
      (∑ J ∈ (forbiddenSets W h).powerset,
        if (J.biUnion fun E => E) ⊆ S then (-1 : ℤ) ^ J.card else 0)
        = if IsProjectiveSidon h S then 1 else 0 := by
    intro S hS
    have hSW : S ⊆ W := (Finset.mem_powersetCard.mp hS).1
    have h1 : (∑ J ∈ (forbiddenSets W h).powerset,
        if (J.biUnion fun E => E) ⊆ S then (-1 : ℤ) ^ J.card else 0)
        = ∑ J ∈ ((forbiddenSets W h).filter (fun E => E ⊆ S)).powerset,
            (-1 : ℤ) ^ J.card := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.biUnion_subset]
      constructor
      · rintro ⟨hJF, hJS⟩ E hE
        exact Finset.mem_filter.mpr ⟨hJF hE, hJS E hE⟩
      · intro hJG
        exact ⟨fun E hE => (Finset.mem_filter.mp (hJG hE)).1,
          fun E hE => (Finset.mem_filter.mp (hJG hE)).2⟩
    rw [h1, Finset.sum_powerset_neg_one_pow_card]
    have hiff : ((forbiddenSets W h).filter (fun E => E ⊆ S) = ∅) ↔ IsProjectiveSidon h S := by
      rw [e9156_sidon hSW, Finset.filter_eq_empty_iff]
    by_cases hs : IsProjectiveSidon h S
    · rw [if_pos (hiff.mpr hs), if_pos hs]
    · rw [if_neg (fun h' => hs (hiff.mp h')), if_neg hs]
  unfold admissibleCount
  simp only []
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_congr rfl hinner,
    Finset.sum_boole]

theorem e9156_pos {K : Type*} [Field K] [Fintype K] [DecidableEq K] (W : Finset K) (h k : ℕ) :
    0 < admissibleCount W h k ↔ ∃ S ⊆ W, S.card = k ∧ IsProjectiveSidon h S := by
  classical
  rw [e9156_adm W h k, Nat.cast_pos, Finset.card_pos]
  constructor
  · rintro ⟨S, hS⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact ⟨S, hS.1.1, hS.1.2, hS.2⟩
  · rintro ⟨S, hSW, hSk, hS⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSW, hSk⟩, hS⟩⟩

theorem e9156_empty {K : Type*} [Field K] [DecidableEq K] (h : ℕ) :
    IsProjectiveSidon h (∅ : Finset K) := by
  intro a b c _
  refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
  intro p hp
  obtain ⟨u, v, hu, -⟩ := e9156_mem.mp hp
  simp at hu

theorem e9156_maxspec {K : Type*} [Field K] [Fintype K] [DecidableEq K] (h : ℕ) :
    (∃ A : Finset K, IsProjectiveSidon h A ∧ A.card = maximumSize K h) ∧
    (∀ A : Finset K, IsProjectiveSidon h A → A.card ≤ maximumSize K h) := by
  have hmem : ∀ k, k ∈ (Finset.range ((Finset.univ : Finset K).card + 1)).filter
      (fun k => 0 < admissibleCount (Finset.univ : Finset K) h k) ↔
        ∃ S : Finset K, S.card = k ∧ IsProjectiveSidon h S := by
    intro k
    rw [Finset.mem_filter, Finset.mem_range, e9156_pos]
    constructor
    · rintro ⟨-, S, -, hSk, hS⟩
      exact ⟨S, hSk, hS⟩
    · rintro ⟨S, hSk, hS⟩
      refine ⟨?_, S, Finset.subset_univ S, hSk, hS⟩
      rw [← hSk]
      exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.subset_univ S))
  constructor
  · have hne : ((Finset.range ((Finset.univ : Finset K).card + 1)).filter
        (fun k => 0 < admissibleCount (Finset.univ : Finset K) h k)).Nonempty :=
      ⟨0, (hmem 0).mpr ⟨∅, rfl, e9156_empty h⟩⟩
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup _ hne id
    obtain ⟨S, hSk, hS⟩ := (hmem k).mp hk
    refine ⟨S, hS, ?_⟩
    unfold maximumSize
    dsimp only
    rw [hkeq, hSk]
    rfl
  · intro A hA
    unfold maximumSize
    dsimp only
    exact Finset.le_sup (f := id) ((hmem A.card).mpr ⟨A, rfl, hA⟩)

theorem e9156_map {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (e : K ≃+* L) (h : ℕ) (A : Finset K) (hA : IsProjectiveSidon h A) :
    IsProjectiveSidon h (A.image e) := by
  intro a b c hd
  have hd' : (e.symm b) ^ 2 - e.symm a * e.symm c ≠ 0 := by
    intro h0
    apply hd
    have := congrArg e h0
    simpa using this
  refine le_trans (Finset.card_le_card_of_injOn (fun p => p.image e.symm) ?_ ?_)
    (hA _ _ _ hd')
  · intro p hp
    obtain ⟨u, v, hu, hv, hne, he, rfl⟩ := e9156_mem.mp hp
    rw [Finset.mem_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    apply e9156_mem.mpr
    refine ⟨x, y, hx, hy, fun hxy => hne (by rw [hxy]), ?_, ?_⟩
    · have := congrArg e.symm he
      simpa using this
    · simp
  · intro p _ q _ hpq
    exact Finset.image_injective e.symm.injective hpq

theorem e9156_iso {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L]
    [DecidableEq L] (hc : Fintype.card L = Fintype.card K) (h : ℕ) :
    maximumSize L h = maximumSize K h := by
  let e : K ≃+* L := FiniteField.ringEquivOfCardEq hc.symm
  obtain ⟨A, hA, hAc⟩ := (e9156_maxspec (K := K) h).1
  obtain ⟨B, hB, hBc⟩ := (e9156_maxspec (K := L) h).1
  apply le_antisymm
  · rw [← hBc, ← Finset.card_image_of_injective B e.symm.injective]
    exact (e9156_maxspec h).2 _ (e9156_map e.symm h B hB)
  · rw [← hAc, ← Finset.card_image_of_injective A e.injective]
    exact (e9156_maxspec h).2 _ (e9156_map e h A hA)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro K _ _ _ h _
  obtain ⟨⟨A, hA, hAc⟩, hmax⟩ := e9156_maxspec (K := K) h
  refine ⟨fun W E hE => e9156_card hE, fun W A hAW => e9156_sidon hAW,
    fun W k => e9156_adm W h k, ?_, ?_, ?_, ⟨A, hA, hAc⟩, hmax,
    fun L _ _ _ hc => e9156_iso hc h⟩
  · exact (e9156_pos _ h _).mpr ⟨A, Finset.subset_univ A, hAc, hA⟩
  · intro W k hpos hk
    obtain ⟨S, hSW, hSk, hS⟩ := (e9156_pos W h k).mp hpos
    obtain ⟨x, hxW, hxS⟩ := Finset.exists_mem_notMem_of_card_lt_card (hSk ▸ hk)
    refine ⟨x, hxW, (e9156_pos _ h k).mpr ⟨S, ?_, hSk, hS⟩⟩
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun hyx => hxS (hyx ▸ hy), hSW hy⟩
  · intro W k hpos hWk
    obtain ⟨S, hSW, hSk, hS⟩ := (e9156_pos W h k).mp hpos
    have hSeq : S = W := Finset.eq_of_subset_of_card_le hSW (by omega)
    rw [← hSeq]
    exact hS
