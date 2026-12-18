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

import Conjecture10_1.Encoding

/-!
# §3. The base map `β`, the set `W(m)` (Lemma 3.1) and collisions `S(m)` (Lemma 3.3)
-/

namespace C10

/-- The base map `β(μ0, j) = μ0 ∪ 1^j` (already weakly decreasing, since `μ0 ≥ 1`). -/
def beta (p : List Nat × Nat) : List Nat := p.1 ++ List.replicate p.2 1

/-- `c(μ)`: the number of parts equal to `1`. -/
def cOnes (μ : List Nat) : Nat := μ.count 1

/-- `μ*`: `μ` with all parts equal to `1` removed. -/
def star (μ : List Nat) : List Nat := μ.filter (fun x => decide (2 ≤ x))

/-- `TauGt t l` expresses `τ(l) > t`, where `τ(l) = max{ i : l_i = l_{i+1} }` (1-indexed,
`0` if there is no repetition): there is a repetition `l_i = l_{i+1}` at a position `i > t`,
i.e. `l = a ++ x :: x :: b` with `|a| + 1 > t`. -/
def TauGt (t : Nat) (l : List Nat) : Prop := ∃ a x b, l = a ++ x :: x :: b ∧ t ≤ a.length

/-- `μ ∈ W` iff `τ(μ*) > 2 c(μ)`. -/
def InW (μ : List Nat) : Prop := TauGt (2 * cOnes μ) (star μ)

/-- `W(m) = { μ ⊢ m : τ(μ*) > 2 c(μ) }`. -/
def W (m : Nat) (μ : List Nat) : Prop := IsPartition m μ ∧ InW μ

/-- Exceptional pairs, the condition part of `S(m)`: `k ≥ 1`, no part `1`, `ℓ(ν) ≥ 2k`,
and `τ(ν) ≤ 2k - 2`, i.e. `ν_{2k-1} > ν_{2k} > ⋯ > ν_ℓ`. -/
def IsExc (p : List Nat × Nat) : Prop :=
  p.2 ≥ 1 ∧ (∀ x ∈ p.1, x ≥ 2) ∧ 2 * p.2 ≤ p.1.length ∧
  (p.1.drop (2 * p.2 - 2)).Pairwise (· > ·)

instance : DecidablePred IsExc := fun p => by unfold IsExc; infer_instance

/-- `S(m) ⊆ A(m)`: the exceptional pairs. -/
def S (m : Nat) (p : List Nat × Nat) : Prop := Admissible m p ∧ IsExc p

/-- A strictly decreasing tail after position `t` rules out `τ > t`. -/
theorem not_tauGt_of_strict {t : Nat} {l : List Nat} (h : (l.drop t).Pairwise (· > ·)) :
    ¬ TauGt t l := by
  rintro ⟨a, x, b, rfl, ht⟩
  rw [List.drop_append_of_le_length ht, List.pairwise_append] at h
  have := List.pairwise_cons.1 h.2.1
  have := this.1 x (by simp)
  omega

/-- `β(μ0, j)` is a partition of `m`. -/
theorem beta_partition {m : Nat} {p : List Nat × Nat} (h : Admissible m p) :
    IsPartition m (beta p) := by
  obtain ⟨⟨hs, hpos, hsum⟩, hjm, -, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · unfold beta
    rw [List.pairwise_append, List.pairwise_replicate]
    refine ⟨hs, Or.inr (Nat.le_refl 1), fun a ha b hb => ?_⟩
    rw [List.mem_replicate] at hb
    have := hpos a ha; omega
  · intro x hx
    unfold beta at hx
    rw [List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | hx
    · exact hpos x hx
    · omega
  · unfold beta
    rw [List.sum_append, sum_replicate']
    omega

theorem star_beta (p : List Nat × Nat) : star (beta p) = star p.1 := by
  unfold star beta
  rw [List.filter_append, List.filter_replicate]
  simp

/-- **Lemma 3.1.** Images of the base map avoid `W`: `τ(μ*) ≤ 2j ≤ 2c(μ)`. -/
theorem lemma2 {m : Nat} {p : List Nat × Nat} (h : Admissible m p) : ¬ InW (beta p) := by
  obtain ⟨-, -, -, hstr⟩ := h
  unfold InW
  intro hW
  obtain ⟨a, x, b, heq, ht⟩ := hW
  have hc : p.2 ≤ cOnes (beta p) := by
    unfold cOnes beta
    rw [List.count_append, List.count_replicate]
    simp
  apply not_tauGt_of_strict (t := 2 * p.2) (l := star (beta p))
  · rw [star_beta]
    exact List.Pairwise.sublist ((List.filter_sublist).drop _) hstr
  · exact ⟨a, x, b, heq, by omega⟩

/-- **Lemma 3.3.** If `β(μ0, j) = β(μ0', j')` with `j < j'` (both admissible), then
`j' = j + 1`, `μ0 = μ0' ∪ (1)` and `(μ0', j') ∈ S(m)`. -/
theorem lemma3 {m : Nat} {μ0 μ0' : List Nat} {j j' : Nat}
    (h : Admissible m (μ0, j)) (h' : Admissible m (μ0', j')) (hjj : j < j')
    (hb : beta (μ0, j) = beta (μ0', j')) :
    j' = j + 1 ∧ μ0 = μ0' ++ [1] ∧ S m (μ0', j') := by
  obtain ⟨⟨hs, hpos, hsum⟩, hjm, hlen, hstr⟩ := h
  obtain ⟨⟨hs', hpos', hsum'⟩, hjm', hlen', hstr'⟩ := h'
  simp only at *
  have hrep : List.replicate j' 1 = List.replicate (j' - j) 1 ++ List.replicate j 1 := by
    rw [List.replicate_append_replicate]; congr 1; omega
  unfold beta at hb
  simp only at hb
  rw [hrep, ← List.append_assoc] at hb
  have hμ : μ0 = μ0' ++ List.replicate (j' - j) 1 := (List.append_inj' hb (by simp)).1
  subst hμ
  have h2j : 2 * j ≤ μ0'.length := by omega
  rw [List.drop_append_of_le_length h2j, List.pairwise_append] at hstr
  obtain ⟨hA, hB, hAB⟩ := hstr
  -- `d = j' - j = 1`
  have hd : j' - j = 1 := by
    have := count_le_one_of_strict hB 1
    rw [List.count_replicate] at this
    simp at this
    omega
  rw [hd] at hAB
  -- `μ0'` has no part `1`
  have hno1 : ∀ x ∈ μ0', x ≥ 2 := by
    intro x hx
    have hx1 := hpos' x hx
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · have hx1' : x = 1 := by omega
      subst hx1'
      have := min_mem_drop hs' hpos' hx (t := 2 * j) (by omega)
      have := hAB 1 this 1 (by simp)
      omega
    · exact hge
  refine ⟨by omega, by rw [hd]; rfl, ⟨⟨hs', hpos', hsum'⟩, hjm', hlen', hstr'⟩, ?_, hno1, hlen', ?_⟩
  · simp; omega
  · simp only
    have : 2 * j' - 2 = 2 * j := by omega
    rw [this]; exact hA

/-- Consequence of Lemma 3.3: `β` is injective on `A(m) \ S(m)`. -/
theorem beta_inj {m : Nat} {p q : List Nat × Nat} (hp : Admissible m p) (hq : Admissible m q)
    (hpS : ¬ IsExc p) (hqS : ¬ IsExc q) (hb : beta p = beta q) : p = q := by
  obtain ⟨μ0, j⟩ := p
  obtain ⟨μ0', j'⟩ := q
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd (lemma3 hp hq hlt hb).2.2.2 hqS
  · subst heq
    unfold beta at hb
    have := (List.append_inj' hb (by simp)).1
    subst this; rfl
  · exact absurd (lemma3 hq hp hgt hb.symm).2.2.2 hpS

end C10
