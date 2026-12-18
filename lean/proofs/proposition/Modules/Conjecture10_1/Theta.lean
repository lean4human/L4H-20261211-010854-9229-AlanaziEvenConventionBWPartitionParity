/-
Kaan Basmacı, A Combinatorial Proof of a Parity-Bias Conjecture for
Non-Unitary Partitions with Parts Separated by Parity, version 2.
Source archive https://zenodo.org/records/24724866/files/lean_proof.zip
DOI https://doi.org/10.5281/zenodo.24724866
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
https://creativecommons.org/licenses/by/4.0/
Adapted to Lean 4.35.0 for Lean4Human. Added attribution, normalized line
endings and updated Lean proof steps where required.
-/

import Conjecture10_1.Rules

/-!
# §4, §6. The map `Θ`, its injectivity, and the missing element `(2m-3, 3)`
-/

namespace C10

/-- Rules A/B (before doubling): `R_A` if `z < k`, else `R_B`. -/
def muII (p : List Nat × Nat) : List Nat :=
  if lastPart p.1 < p.2 then RA p.1 p.2 else RB p.1 p.2

/-- `Θ` on admissible pairs: rule 0 off `S(m)`; on `S(m)` rule 1 for `k = 1`,
rules A/B for `k ≥ 2`. -/
def ThetaPair (p : List Nat × Nat) : List Nat :=
  if IsExc p then (if p.2 = 1 then rule1 p.1 else double (muII p)) else double (beta p)

theorem ThetaPair_cases (p : List Nat × Nat) :
    (¬ IsExc p ∧ ThetaPair p = double (beta p)) ∨
    (IsExc p ∧ p.2 = 1 ∧ ThetaPair p = rule1 p.1) ∨
    (IsExc p ∧ 2 ≤ p.2 ∧ ThetaPair p = double (muII p)) := by
  unfold ThetaPair
  by_cases he : IsExc p
  · rw [ite_eq_left he]
    by_cases h1 : p.2 = 1
    · rw [ite_eq_left h1]; exact Or.inr (Or.inl ⟨he, h1, rfl⟩)
    · rw [ite_eq_right h1]; exact Or.inr (Or.inr ⟨he, by have := he.1; omega, rfl⟩)
  · rw [ite_eq_right he]; exact Or.inl ⟨he, rfl⟩

theorem muII_facts {m : Nat} {p : List Nat × Nat} (h : S m p) (hk : 2 ≤ p.2) :
    IsPartition m (muII p) ∧ InW (muII p) := by
  obtain ⟨ν, k⟩ := p
  unfold muII
  by_cases hz : lastPart ν < k
  · rw [ite_eq_left hz]; exact ⟨(RA_facts h hz).1, (RA_facts h hz).2.1⟩
  · rw [ite_eq_right hz]; exact ⟨(RB_facts h hk hz).1, (RB_facts h hk hz).2.1⟩

theorem min_unique {l : List Nat} {a b : Nat} (ha : 0 < l.count a) (hb : 0 < l.count b)
    (ha' : ∀ y ∈ l, a ≤ y) (hb' : ∀ y ∈ l, b ≤ y) : a = b := by
  have h1 := ha' b (List.count_pos_iff.1 hb)
  have h2 := hb' a (List.count_pos_iff.1 ha)
  omega

/-- A rule-A image is never a rule-B image (signature table, row A vs B1/B2/B3). -/
theorem sigA_not_sigB {μ ν : List Nat} {k z k' : Nat} (hA : SigA μ ν k z) (hB : SigB μ k') :
    False := by
  obtain ⟨hc, -, -, hmin, hcz⟩ := hA
  rcases hB with ⟨hc1, -, hc2⟩ | ⟨hc0, -⟩ | ⟨hc0, -⟩
  · have := min_unique (l := star μ) (by omega) (by omega) hmin (fun y hy => star_ge_two hy)
    subst this
    omega
  · omega
  · omega

/-- Two rule-B images with the same `μ` have the same `k`. -/
theorem sigB_k {μ : List Nat} {k k' : Nat} (hB : SigB μ k) (hB' : SigB μ k') : k = k' := by
  rcases hB with ⟨hc, hk, -⟩ | ⟨hc, hmin, hcnt⟩ | ⟨hc, hk3, hmin, hcnt⟩ <;>
  rcases hB' with ⟨hc', hk', -⟩ | ⟨hc', hmin', hcnt'⟩ | ⟨hc', hk3', hmin', hcnt'⟩
  · omega
  · omega
  · omega
  · omega
  · exact min_unique (by omega) (by omega) hmin hmin'
  · have := min_unique (l := star μ) (by omega) (by omega) hmin hmin'
    subst this; omega
  · omega
  · have := min_unique (l := star μ) (by omega) (by omega) hmin hmin'
    rw [← this] at hcnt'; omega
  · have := min_unique (l := star μ) (by omega) (by omega) hmin hmin'
    omega

/-- Injectivity on class (II): the signature table identifies the rule and `k`. -/
theorem muII_inj {m : Nat} {p q : List Nat × Nat} (hp : S m p) (hq : S m q)
    (hkp : 2 ≤ p.2) (hkq : 2 ≤ q.2) (h : muII p = muII q) : p = q := by
  obtain ⟨ν, k⟩ := p
  obtain ⟨ν', k'⟩ := q
  simp only at hkp hkq
  unfold muII at h
  simp only at h
  by_cases hz : lastPart ν < k <;> by_cases hz' : lastPart ν' < k'
  · rw [ite_eq_left hz, ite_eq_left hz'] at h
    obtain ⟨-, -, hc, hk, hst, -, -⟩ := RA_facts hp hz
    obtain ⟨-, -, hc', hk', hst', -, -⟩ := RA_facts hq hz'
    rw [h] at hc hk hst
    rw [hst] at hst'
    obtain ⟨h1, h2⟩ := List.append_inj' hst' rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h1
    rw [h2] at hk
    rw [Prod.mk.injEq]; exact ⟨rfl, by omega⟩
  · rw [ite_eq_left hz, ite_eq_right hz'] at h
    have hA := (RA_facts hp hz).2.2
    have hB := (RB_facts hq hkq hz').2.2
    rw [h] at hA
    exact (sigA_not_sigB hA hB).elim
  · rw [ite_eq_right hz, ite_eq_left hz'] at h
    have hB := (RB_facts hp hkp hz).2.2
    have hA := (RA_facts hq hz').2.2
    rw [h] at hB
    exact (sigA_not_sigB hA hB).elim
  · rw [ite_eq_right hz, ite_eq_right hz'] at h
    have hB := (RB_facts hp hkp hz).2.2
    have hB' := (RB_facts hq hkq hz').2.2
    rw [h] at hB
    have hkk := sigB_k hB hB'
    subst hkk
    rw [RB_inj hp hq h]

/-- `Θ` maps `A(m)` into `Q_od^eu(2m)` (§5). -/
theorem ThetaPair_mem {m : Nat} {p : List Nat × Nat} (h : Admissible m p) :
    IsQ_od_eu (2 * m) (ThetaPair p) := by
  rcases ThetaPair_cases p with ⟨-, he⟩ | ⟨hS, hk, he⟩ | ⟨hS, hk, he⟩
  · rw [he]; exact double_mem (beta_partition h)
  · rw [he]
    obtain ⟨ν, k⟩ := p
    simp only at hk; subst hk
    exact rule1_mem ⟨h, hS⟩
  · rw [he]; exact double_mem (muII_facts ⟨h, hS⟩ hk).1

/-- `Θ` is injective on `A(m)` (§6): classes (I), (II), (III) are disjoint, and `Θ` is
injective on each class. -/
theorem ThetaPair_inj {m : Nat} {p q : List Nat × Nat} (hp : Admissible m p)
    (hq : Admissible m q) (h : ThetaPair p = ThetaPair q) : p = q := by
  have hlen1 : ∀ {r : List Nat × Nat}, IsExc r → 2 ≤ r.1.length := fun hr => by
    have := hr.1; have := hr.2.2.1; omega
  rcases ThetaPair_cases p with ⟨hpS, hpe⟩ | ⟨hpS, hpk, hpe⟩ | ⟨hpS, hpk, hpe⟩ <;>
  rcases ThetaPair_cases q with ⟨hqS, hqe⟩ | ⟨hqS, hqk, hqe⟩ | ⟨hqS, hqk, hqe⟩ <;>
  rw [hpe, hqe] at h
  -- (I) vs (I): Lemma 3.3
  · exact beta_inj hp hq hpS hqS (double_inj h)
  -- (I) vs (III): parity
  · obtain ⟨x, hx, hodd⟩ := rule1_has_odd (hlen1 hqS)
    rw [← h] at hx; have := even_of_mem_double hx; omega
  -- (I) vs (II): `W(m)` separates them (Lemma 3.1)
  · have h1 := double_inj h
    exact absurd (h1 ▸ (muII_facts ⟨hq, hqS⟩ hqk).2) (lemma2 hp)
  -- (III) vs (I)
  · obtain ⟨x, hx, hodd⟩ := rule1_has_odd (hlen1 hpS)
    rw [h] at hx; have := even_of_mem_double hx; omega
  -- (III) vs (III): halving recovers `ν`
  · have := congrArg (List.map (· / 2)) h
    rw [half_rule1, half_rule1] at this
    obtain ⟨ν, k⟩ := p
    obtain ⟨ν', k'⟩ := q
    simp only at hpk hqk this
    rw [this, hpk, hqk]
  -- (III) vs (II)
  · obtain ⟨x, hx, hodd⟩ := rule1_has_odd (hlen1 hpS)
    rw [h] at hx; have := even_of_mem_double hx; omega
  -- (II) vs (I)
  · have h1 := double_inj h
    exact absurd (h1 ▸ (muII_facts ⟨hp, hpS⟩ hpk).2) (lemma2 hq)
  -- (II) vs (III)
  · obtain ⟨x, hx, hodd⟩ := rule1_has_odd (hlen1 hqS)
    rw [← h] at hx; have := even_of_mem_double hx; omega
  -- (II) vs (II): signature table
  · exact muII_inj ⟨hp, hpS⟩ ⟨hq, hqS⟩ hpk hqk (double_inj h)

/-- `3` is never a part of `Θ(λ)`: classes (I), (II) have only even parts, and both odd
parts of a rule-1 image are `≥ 5`. -/
theorem three_not_mem_ThetaPair (p : List Nat × Nat) : 3 ∉ ThetaPair p := by
  intro h3
  rcases ThetaPair_cases p with ⟨-, he⟩ | ⟨hS, -, he⟩ | ⟨-, -, he⟩
  · rw [he] at h3; have := even_of_mem_double h3; omega
  · rw [he] at h3; exact three_not_mem_rule1 hS.2.1 h3
  · rw [he] at h3; have := even_of_mem_double h3; omega

end C10

open C10

/-- **The map `Θ : Q_ed^ou(2m) → Q_od^eu(2m) \ {(2m-3, 3)}`**, `Θ = Θ_pair ∘ E`. -/
def Theta (l : List Nat) : List Nat := ThetaPair (E l)

/-! ## The required statements about `Θ` on `Q_ed^ou(2m)` -/

theorem Theta_mem {m : Nat} {l : List Nat} (h : IsQ_ed_ou (2 * m) l) :
    IsQ_od_eu (2 * m) (Theta l) :=
  ThetaPair_mem (E_admissible h)

theorem Theta_inj {m : Nat} {l l' : List Nat} (h : IsQ_ed_ou (2 * m) l)
    (h' : IsQ_ed_ou (2 * m) l') (he : Theta l = Theta l') : l = l' :=
  E_inj h h' (ThetaPair_inj (E_admissible h) (E_admissible h') he)

theorem Theta_ne_witness {m : Nat} {l : List Nat} (_hm : m ≥ 4) (_h : IsQ_ed_ou (2 * m) l) :
    Theta l ≠ [2 * m - 3, 3] := by
  intro he
  apply three_not_mem_ThetaPair (E l)
  unfold Theta at he
  rw [he]; simp

theorem witness_mem {m : Nat} (hm : m ≥ 4) : IsQ_od_eu (2 * m) [2 * m - 3, 3] := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp; omega
  · intro x hx; simp at hx; omega
  · simp; omega
  · intro x hx; simp at hx; omega
  · have h1 : (2 * m - 3) % 2 = 1 := by omega
    simp [h1]; omega
  · intro e he h1 o _ _
    simp at he
    omega
