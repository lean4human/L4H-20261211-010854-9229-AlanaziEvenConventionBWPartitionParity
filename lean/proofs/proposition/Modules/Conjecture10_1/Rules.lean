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

import Conjecture10_1.BaseMap

/-!
# §3–§5. Facts F1–F3 and the rules 0, 1, A, B

For an exceptional pair `(ν, k) ∈ S(m)` with `L = ℓ(ν)` and `z = ν_L`:
* Rule 1 (`k = 1`): `(2ν_1, …, 2ν_{L-2}, 2ν_{L-1}+1, 2ν_L+1)`;
* Rule A (`k ≥ 2`, `z < k`): `2·R_A(ν,k)` with `R_A(ν,k) = ν ∪ (z) ∪ 1^{k-z}`;
* Rule B (`k ≥ 2`, `z ≥ k`): `2·R_B(ν,k)` with `R_B(ν,k) = dec_{2k}(ν) ∪ (k,k,k)`.
-/

namespace C10

/-- `z = ν_L`, the last (smallest) part. -/
def lastPart (ν : List Nat) : Nat := ν.getLastD 0

/-- `dec_q(ν)`: subtract `1` from each of the last `q` parts. -/
def decTail (q : Nat) (l : List Nat) : List Nat :=
  l.take (l.length - q) ++ (l.drop (l.length - q)).map (· - 1)

/-- `2μ`: double every part. -/
def double (μ : List Nat) : List Nat := μ.map (2 * ·)

/-- Rule 1 output. -/
def rule1 (ν : List Nat) : List Nat :=
  (ν.take (ν.length - 2)).map (2 * ·) ++ (ν.drop (ν.length - 2)).map (2 * · + 1)

/-- `R_A(ν, k) = ν ∪ (z) ∪ 1^{k-z}`. -/
def RA (ν : List Nat) (k : Nat) : List Nat :=
  ν ++ [lastPart ν] ++ List.replicate (k - lastPart ν) 1

/-- `R_B(ν, k) = dec_{2k}(ν) ∪ (k, k, k)` (multiset union, sorted decreasingly). -/
def RB (ν : List Nat) (k : Nat) : List Nat := sortDesc (decTail (2 * k) ν ++ [k, k, k])

/-! ## Facts F1–F3 -/

/-- **F1/F2.** An exceptional pair has the shape `ν = ν' ++ [z]` with `z ≥ 2` occurring once
and every other part `> z`. -/
theorem exc_structure {m : Nat} {ν : List Nat} {k : Nat} (h : S m (ν, k)) :
    ∃ ν' z, ν = ν' ++ [z] ∧ 2 ≤ z ∧ (∀ x ∈ ν', z < x) ∧ 2 * k ≤ ν'.length + 1 ∧
      ν'.Pairwise (· ≥ ·) ∧ ν'.sum + z + k = m ∧ 1 ≤ k := by
  obtain ⟨⟨⟨hs, -, hsum⟩, hkm, hlen, -⟩, hk1, hge2, -, hstr⟩ := h
  simp only at *
  have hne : ν ≠ [] := by intro h; subst h; simp at hlen; omega
  obtain ⟨ν', z, rfl⟩ : ∃ ν' z, ν = ν' ++ [z] :=
    ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  rw [List.pairwise_append] at hs
  obtain ⟨hs1, -, hcross⟩ := hs
  have hz : 2 ≤ z := hge2 z (by simp)
  have hlen' : 2 * k ≤ ν'.length + 1 := by simp at hlen; omega
  have hge : ∀ x ∈ ν', z ≤ x := fun x hx => hcross x hx z (by simp)
  rw [List.drop_append_of_le_length (by omega), List.pairwise_append] at hstr
  have hgt : ∀ x ∈ ν', z < x := by
    intro x hx
    rcases Nat.lt_or_ge z x with h1 | h1
    · exact h1
    · have hxz : x = z := by have := hge x hx; omega
      rw [hxz] at hx
      have h2 := min_mem_drop hs1 hge hx (t := 2 * k - 2) (by omega)
      have := hstr.2.2 z h2 z (by simp)
      omega
  refine ⟨ν', z, rfl, hz, hgt, hlen', hs1, ?_, hk1⟩
  rw [List.sum_append] at hsum; simp at hsum; omega

/-- **F3.** For `k = 1` the partition `ν` has distinct parts. -/
theorem exc_one_strict {m : Nat} {ν : List Nat} (h : S m (ν, 1)) : ν.Pairwise (· > ·) := by
  have := h.2.2.2.2
  simpa using this

/-! ## Doubling (rules 0, A, B land in `2·P(m)`) -/

theorem double_mem {m : Nat} {μ : List Nat} (h : IsPartition m μ) : IsQ_od_eu (2 * m) (double μ) := by
  obtain ⟨hs, hpos, hsum⟩ := h
  have hnoodd : (double μ).filter (fun x => x % 2 == 1) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    unfold double at hx; simp only [List.mem_map] at hx
    obtain ⟨a, -, rfl⟩ := hx; simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold double; rw [List.pairwise_map]; exact hs.imp (fun h => by omega)
  · intro x hx; unfold double at hx; simp only [List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx; have := hpos a ha; omega
  · unfold double; rw [sum_map_double, hsum]
  · intro x hx; unfold double at hx; simp only [List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx; have := hpos a ha; omega
  · rw [hnoodd]; exact List.Pairwise.nil
  · intro e _ _ o ho h1
    unfold double at ho; simp only [List.mem_map] at ho
    obtain ⟨a, -, rfl⟩ := ho; omega

theorem double_inj {a b : List Nat} (h : double a = double b) : a = b := by
  rw [← map_half_double a, ← map_half_double b]; exact congrArg (List.map (· / 2)) h

theorem even_of_mem_double {μ : List Nat} {x : Nat} (h : x ∈ double μ) : x % 2 = 0 := by
  unfold double at h; simp only [List.mem_map] at h
  obtain ⟨a, -, rfl⟩ := h; omega

/-! ## Rule 1 -/

theorem rule1_mem {m : Nat} {ν : List Nat} (h : S m (ν, 1)) : IsQ_od_eu (2 * m) (rule1 ν) := by
  have hstr := exc_one_strict h
  obtain ⟨⟨⟨-, -, hsum⟩, hkm, hlen, -⟩, -, hge2, -, -⟩ := h
  simp only at hsum hkm hlen hge2
  have hsplit := List.take_append_drop (ν.length - 2) ν
  have hstr' := hstr
  rw [← hsplit, List.pairwise_append] at hstr'
  obtain ⟨hT, hR, hTR⟩ := hstr'
  have hlenR : (ν.drop (ν.length - 2)).length = 2 := by simp; omega
  have hgeT : ∀ x ∈ ν.take (ν.length - 2), 2 ≤ x := fun x hx => hge2 x (List.mem_of_mem_take hx)
  have hgeR : ∀ x ∈ ν.drop (ν.length - 2), 2 ≤ x := fun x hx => hge2 x (List.mem_of_mem_drop hx)
  have hfodd : (rule1 ν).filter (fun x => x % 2 == 1) = (ν.drop (ν.length - 2)).map (2 * · + 1) := by
    unfold rule1
    rw [List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.nil_append]
    · intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, -, rfl⟩ := hx; simp
    · intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, -, rfl⟩ := hx; simp
  have hmem : ∀ x ∈ rule1 ν, (∃ a ∈ ν.take (ν.length - 2), x = 2 * a) ∨
      (∃ a ∈ ν.drop (ν.length - 2), x = 2 * a + 1) := by
    intro x hx
    unfold rule1 at hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  have hge : ∀ x ∈ rule1 ν, 2 ≤ x := by
    intro x hx
    rcases hmem x hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have := hgeT a ha; omega
    · have := hgeR a ha; omega
  refine ⟨⟨?_, fun x hx => by have := hge x hx; omega, ?_⟩, hge, ?_, ?_⟩
  · unfold rule1
    rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨hT.imp (fun h => by omega), hR.imp (fun h => by omega), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have := hTR a' ha' b' hb'; omega
  · unfold rule1
    rw [List.sum_append, sum_map_double, sum_map_double_succ, hlenR]
    have := sum_take_add_sum_drop (ν.length - 2) ν
    omega
  · rw [hfodd, List.pairwise_map]; exact hR.imp (fun h => by omega)
  · intro e he h1 o ho h2
    rcases hmem e he with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rcases hmem o ho with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · omega
      · have := hTR a ha b hb; omega
    · omega

theorem half_rule1 (ν : List Nat) : (rule1 ν).map (· / 2) = ν := by
  unfold rule1
  rw [List.map_append, map_half_double, map_half_double_succ, List.take_append_drop]

theorem rule1_has_odd {ν : List Nat} (h : 2 ≤ ν.length) : ∃ x ∈ rule1 ν, x % 2 = 1 := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (l := ν.drop (ν.length - 2)) (by simp; omega)
  refine ⟨2 * b + 1, ?_, by omega⟩
  unfold rule1
  rw [List.mem_append, List.mem_map, List.mem_map]
  exact Or.inr ⟨b, hb, rfl⟩

/-- Every rule-1 image has both odd parts `≥ 5`; in particular `3` is not a part. -/
theorem three_not_mem_rule1 {ν : List Nat} (h : ∀ x ∈ ν, 2 ≤ x) : 3 ∉ rule1 ν := by
  intro h3
  unfold rule1 at h3
  simp only [List.mem_append, List.mem_map] at h3
  rcases h3 with ⟨a, -, ha⟩ | ⟨a, ha', ha⟩
  · omega
  · have := h a (List.mem_of_mem_drop ha'); omega

/-! ## Rule A -/

theorem RA_eq (ν' : List Nat) (z k : Nat) :
    RA (ν' ++ [z]) k = ν' ++ [z, z] ++ List.replicate (k - z) 1 := by
  unfold RA lastPart
  simp

/-- The data used to identify a rule-A image (signature `c ≥ 1`, `m_s = 2`). -/
def SigA (μ : List Nat) (ν : List Nat) (k z : Nat) : Prop :=
  1 ≤ cOnes μ ∧ cOnes μ + z = k ∧ star μ = ν ++ [z] ∧ (∀ y ∈ star μ, z ≤ y) ∧
    (star μ).count z = 2

theorem RA_facts {m : Nat} {ν : List Nat} {k : Nat} (h : S m (ν, k)) (hk : lastPart ν < k) :
    IsPartition m (RA ν k) ∧ InW (RA ν k) ∧ SigA (RA ν k) ν k (lastPart ν) := by
  obtain ⟨ν', z, rfl, hz, hgt, hlen, hs, hsum, -⟩ := exc_structure h
  have hl : lastPart (ν' ++ [z]) = z := by simp [lastPart]
  simp only [hl] at hk ⊢
  rw [RA_eq]
  have hstar : star (ν' ++ [z, z] ++ List.replicate (k - z) 1) = ν' ++ [z, z] := by
    unfold star
    rw [List.filter_append, List.filter_append, List.filter_replicate,
      List.filter_eq_self.2 (fun x hx => by have := hgt x hx; simp; omega)]
    simp; omega
  have hc : cOnes (ν' ++ [z, z] ++ List.replicate (k - z) 1) = k - z := by
    unfold cOnes
    have : ν'.count 1 = 0 := List.count_eq_zero.2 (fun h1 => by have := hgt 1 h1; omega)
    have hz1 : z ≠ 1 := by omega
    simp [this, hz1]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.pairwise_append, List.pairwise_append, List.pairwise_replicate]
    refine ⟨⟨hs, by simp, ?_⟩, Or.inr (Nat.le_refl 1), ?_⟩
    · intro a ha b hb; simp at hb; have := hgt a ha; omega
    · intro a ha b hb
      rw [List.mem_replicate] at hb
      simp only [List.mem_append] at ha
      rcases ha with ha | ha
      · have := hgt a ha; omega
      · simp at ha; omega
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (hx | hx) | hx
    · have := hgt x hx; omega
    · simp at hx; omega
    · omega
  · rw [List.sum_append, List.sum_append, sum_replicate']; simp; omega
  · unfold InW
    rw [hstar, hc]
    exact ⟨ν', z, [], rfl, by omega⟩
  · refine ⟨by omega, by omega, by rw [hstar]; simp, ?_, ?_⟩
    · rw [hstar]; intro y hy
      simp only [List.mem_append] at hy
      rcases hy with hy | hy
      · have := hgt y hy; omega
      · simp at hy; omega
    · rw [hstar]
      have : ν'.count z = 0 := List.count_eq_zero.2 (fun h1 => by have := hgt z h1; omega)
      simp [this]

/-! ## Rule B -/

theorem length_decTail (q : Nat) (l : List Nat) : (decTail q l).length = l.length := by
  unfold decTail; simp

theorem decTail_sorted (q : Nat) {l : List Nat} (h : l.Pairwise (· ≥ ·)) :
    (decTail q l).Pairwise (· ≥ ·) := by
  have h' := h
  rw [← List.take_append_drop (l.length - q) l, List.pairwise_append] at h'
  obtain ⟨hT, hR, hTR⟩ := h'
  unfold decTail
  rw [List.pairwise_append, List.pairwise_map]
  refine ⟨hT, hR.imp (fun h => by omega), ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at hb
  obtain ⟨b', hb', rfl⟩ := hb
  have := hTR a ha b' hb'; omega

theorem decTail_inj {q : Nat} {l l' : List Nat} (hl : ∀ x ∈ l, 1 ≤ x) (hl' : ∀ x ∈ l', 1 ≤ x)
    (h : decTail q l = decTail q l') : l = l' := by
  have hL : l.length = l'.length := by
    rw [← length_decTail q l, ← length_decTail q l', h]
  unfold decTail at h
  rw [hL] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp; omega)
  have h2' : l.drop (l'.length - q) = l'.drop (l'.length - q) :=
    map_pred_inj (fun x hx => hl x (List.mem_of_mem_drop hx))
      (fun x hx => hl' x (List.mem_of_mem_drop hx)) h2
  calc l = l.take (l'.length - q) ++ l.drop (l'.length - q) := (List.take_append_drop _ l).symm
    _ = l'.take (l'.length - q) ++ l'.drop (l'.length - q) := by rw [h1, h2']
    _ = l' := List.take_append_drop _ l'

theorem decTail_snoc (ν' : List Nat) (z k : Nat) (hk : 1 ≤ k) (hlen : 2 * k ≤ ν'.length + 1)
    (hgt : ∀ x ∈ ν', z < x) :
    ∃ D', decTail (2 * k) (ν' ++ [z]) = D' ++ [z - 1] ∧ D'.length = ν'.length ∧
      (∀ y ∈ D', z ≤ y) ∧ D'.sum + (2 * k - 1) = ν'.sum := by
  have hr : (ν' ++ [z]).length - 2 * k ≤ ν'.length := by simp; omega
  refine ⟨ν'.take ((ν' ++ [z]).length - 2 * k) ++
      (ν'.drop ((ν' ++ [z]).length - 2 * k)).map (· - 1), ?_, ?_, ?_, ?_⟩
  · unfold decTail
    rw [List.take_append_of_le_length hr, List.drop_append_of_le_length hr]
    simp
  · simp; omega
  · intro y hy
    simp only [List.mem_append, List.mem_map] at hy
    rcases hy with hy | ⟨x, hx, rfl⟩
    · have := hgt y (List.mem_of_mem_take hy); omega
    · have := hgt x (List.mem_of_mem_drop hx); omega
  · rw [List.sum_append]
    have h1 := sum_map_pred (l := ν'.drop ((ν' ++ [z]).length - 2 * k))
      (fun x hx => by have := hgt x (List.mem_of_mem_drop hx); omega)
    have h2 := sum_take_add_sum_drop ((ν' ++ [z]).length - 2 * k) ν'
    have h3 : (ν'.drop ((ν' ++ [z]).length - 2 * k)).length = 2 * k - 1 := by simp; omega
    omega

/-- The data used to identify a rule-B image (sub-cases B3, B1, B2 of the signature table). -/
def SigB (μ : List Nat) (k : Nat) : Prop :=
  (cOnes μ = 1 ∧ k = 2 ∧ 3 ≤ (star μ).count 2) ∨
  (cOnes μ = 0 ∧ (∀ y ∈ star μ, k ≤ y) ∧ 3 ≤ (star μ).count k) ∨
  (cOnes μ = 0 ∧ 3 ≤ k ∧ (∀ y ∈ star μ, k - 1 ≤ y) ∧ (star μ).count (k - 1) = 1)

theorem star_ge_two {μ : List Nat} {y : Nat} (h : y ∈ star μ) : 2 ≤ y := by
  unfold star at h; simpa using (List.mem_filter.1 h).2

theorem star_sorted {μ : List Nat} (h : μ.Pairwise (· ≥ ·)) : (star μ).Pairwise (· ≥ ·) :=
  h.filter _

theorem RB_facts {m : Nat} {ν : List Nat} {k : Nat} (h : S m (ν, k)) (hk2 : 2 ≤ k)
    (hk : ¬ lastPart ν < k) :
    IsPartition m (RB ν k) ∧ InW (RB ν k) ∧ SigB (RB ν k) k := by
  obtain ⟨ν', z, rfl, hz, hgt, hlen, hs, hsum, hk1⟩ := exc_structure h
  have hl : lastPart (ν' ++ [z]) = z := by simp [lastPart]
  rw [hl] at hk
  obtain ⟨D', hD, hDlen, hDge, hDsum⟩ := decTail_snoc ν' z k hk1 hlen hgt
  have hperm : (RB (ν' ++ [z]) k).Perm (D' ++ [z - 1] ++ [k, k, k]) := by
    unfold RB; rw [hD]; exact sortDesc_perm _
  have hsorted : (RB (ν' ++ [z]) k).Pairwise (· ≥ ·) := sortDesc_sorted _
  have hD1 : D'.count 1 = 0 := List.count_eq_zero.2 (fun h1 => by have := hDge 1 h1; omega)
  have hcount : ∀ x, (RB (ν' ++ [z]) k).count x = (D' ++ [z - 1] ++ [k, k, k]).count x :=
    fun x => hperm.count_eq x
  have hstarperm : (star (RB (ν' ++ [z]) k)).Perm
      ((D' ++ [z - 1] ++ [k, k, k]).filter (fun x => decide (2 ≤ x))) := hperm.filter _
  have hfD : D'.filter (fun x => decide (2 ≤ x)) = D' :=
    List.filter_eq_self.2 (fun x hx => by have := hDge x hx; simp; omega)
  have hscount : ∀ x, 2 ≤ x → (star (RB (ν' ++ [z]) k)).count x =
      (D' ++ [z - 1] ++ [k, k, k]).count x := by
    intro x hx
    rw [hstarperm.count_eq x, List.filter_append, List.filter_append, hfD]
    by_cases hz1 : 2 ≤ z - 1
    · simp [hz1, hk2]
    · have : z - 1 ≠ x := by omega
      simp [List.count_cons, hz1, this, Nat.le_trans (by decide : 2 ≤ 2) hk2]
  have hk3 : 3 ≤ (D' ++ [z - 1] ++ [k, k, k]).count k := by
    rw [List.count_append]
    have : List.count k [k, k, k] = 3 := by simp
    omega
  have hsmem : ∀ y ∈ star (RB (ν' ++ [z]) k), y ∈ D' ∨ y = z - 1 ∨ y = k := by
    intro y hy
    have := (hperm.mem_iff).1 (List.mem_filter.1 hy).1
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at this
    rcases this with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · right; right; omega
  have hc : cOnes (RB (ν' ++ [z]) k) = if z = 2 then 1 else 0 := by
    unfold cOnes
    rw [hcount 1]
    have hk1' : k ≠ 1 := by omega
    by_cases hz2 : z = 2
    · simp [hD1, hk1', hz2]
    · have : z - 1 ≠ 1 := by omega
      simp [hD1, hk1', hz2, this]
  refine ⟨⟨hsorted, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [hperm.mem_iff] at hx
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with (hx | hx) | hx
    · have := hDge x hx; omega
    · omega
    · omega
  · rw [hperm.sum_nat]; simp; omega
  · -- membership in `W`
    unfold InW
    by_cases hz2 : z = 2
    · -- B3
      have hk2' : k = 2 := by omega
      rw [hc, ite_eq_left hz2]
      have hc2 : 2 ≤ (star (RB (ν' ++ [z]) k)).count 2 := by
        rw [hscount 2 (Nat.le_refl 2), List.count_append]
        have : List.count 2 [k, k, k] = 3 := by simp [hk2']
        omega
      obtain ⟨a, ha⟩ := exists_last_two (star_sorted hsorted) (fun y hy => star_ge_two hy) hc2
      refine ⟨a, 2, [], ha, ?_⟩
      have hl1 := congrArg List.length ha
      rw [hstarperm.length_eq, List.filter_append, List.filter_append, hfD] at hl1
      simp [hz2, hk2'] at hl1
      omega
    · rw [hc, ite_eq_right hz2]
      have hck : 2 ≤ (star (RB (ν' ++ [z]) k)).count k := by
        rw [hscount k hk2]; omega
      obtain ⟨a, b, hab⟩ := exists_adj_of_count (star_sorted hsorted) hck
      exact ⟨a, k, b, hab, by omega⟩
  · unfold SigB
    rw [hc]
    by_cases hz2 : z = 2
    · left
      have hk2' : k = 2 := by omega
      refine ⟨by simp [hz2], hk2', ?_⟩
      rw [hscount 2 (Nat.le_refl 2), List.count_append]
      have : List.count 2 [k, k, k] = 3 := by simp [hk2']
      omega
    · right
      rw [ite_eq_right hz2]
      by_cases hzk : k < z
      · left
        refine ⟨rfl, ?_, ?_⟩
        · intro y hy
          rcases hsmem y hy with hy | hy | hy
          · have := hDge y hy; omega
          · omega
          · omega
        · rw [hscount k hk2]; exact hk3
      · right
        have hzk' : z = k := by omega
        refine ⟨rfl, by omega, ?_, ?_⟩
        · intro y hy
          rcases hsmem y hy with hy | hy | hy
          · have := hDge y hy; omega
          · omega
          · omega
        · rw [hscount (k - 1) (by omega)]
          have hD0 : D'.count (k - 1) = 0 :=
            List.count_eq_zero.2 (fun h1 => by have := hDge _ h1; omega)
          have hne : k ≠ k - 1 := by omega
          simp [hD0, hzk', hne]

/-- Rule B is injective for a fixed `k`: `ν = inc_{2k}(R_B(ν,k) \ {k,k,k})`. -/
theorem RB_inj {m : Nat} {ν ν' : List Nat} {k : Nat} (h : S m (ν, k)) (h' : S m (ν', k))
    (heq : RB ν k = RB ν' k) : ν = ν' := by
  have hs := h.1.1.1
  have hs' := h'.1.1.1
  have hpos := h.1.1.2.1
  have hpos' := h'.1.1.2.1
  have hp : (decTail (2 * k) ν ++ [k, k, k]).Perm (decTail (2 * k) ν' ++ [k, k, k]) := by
    have := (sortDesc_perm (decTail (2 * k) ν ++ [k, k, k])).symm
    unfold RB at heq
    rw [heq] at this
    exact this.trans (sortDesc_perm _)
  rw [List.perm_append_right_iff] at hp
  have := eq_of_perm_of_sorted (decTail_sorted _ hs) (decTail_sorted _ hs') hp
  exact decTail_inj hpos hpos' this

end C10
