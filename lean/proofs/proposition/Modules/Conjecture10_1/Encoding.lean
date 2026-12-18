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

import Conjecture10_1.Defs
import Conjecture10_1.Lemmas

/-!
# §2. Encoding `Q_ed^ou(2m)` by admissible pairs `(μ0, j)` (Lemma 2.2)

`E λ = (μ0, j)` where `μ0` halves every part (`(o-1)/2 = o/2` for odd `o`, `e/2` for even `e`)
and `j` is half the number of odd parts. `D` is the inverse.
-/

namespace C10

/-- Number of odd parts. -/
def oddCount (l : List Nat) : Nat := (l.filter (fun x => x % 2 == 1)).length

/-- The encoding `E : Q_ed^ou(2m) → A(m)`. -/
def E (l : List Nat) : List Nat × Nat := (l.map (· / 2), oddCount l / 2)

/-- The decoding `D : A(m) → Q_ed^ou(2m)`: odd parts `2μ0_i+1` for `i ≤ 2j`,
even parts `2μ0_i` for `i > 2j`. -/
def D (p : List Nat × Nat) : List Nat :=
  (p.1.take (2 * p.2)).map (2 * · + 1) ++ (p.1.drop (2 * p.2)).map (2 * ·)

/-- `(μ0, j)` is admissible of weight `m`: `μ0` is a partition of `m - j` (with `j ≤ m`),
`ℓ(μ0) ≥ 2j`, and the parts after position `2j` are strictly decreasing. -/
def Admissible (m : Nat) (p : List Nat × Nat) : Prop :=
  IsPartition (m - p.2) p.1 ∧ p.2 ≤ m ∧ 2 * p.2 ≤ p.1.length ∧
  (p.1.drop (2 * p.2)).Pairwise (· > ·)

/-- In an element of `Q_ed^ou`, all odd parts precede all even parts. -/
theorem odd_even_split {l : List Nat} (hs : l.Pairwise (· ≥ ·))
    (hoe : ∀ o ∈ l, o % 2 = 1 → ∀ e ∈ l, e % 2 = 0 → o > e) :
    l = l.filter (fun x => x % 2 == 1) ++ l.filter (fun x => x % 2 == 0) := by
  induction l with
  | nil => simp
  | cons x r ih =>
    rw [List.pairwise_cons] at hs
    have ih' := ih hs.2 (fun o ho h1 e he h2 => hoe o (by simp [ho]) h1 e (by simp [he]) h2)
    by_cases hx : x % 2 = 1
    · have hx' : ¬ (x % 2 = 0) := by omega
      simp only [List.filter_cons, hx, beq_iff_eq, ite_true, List.cons_append]
      exact congrArg (x :: ·) ih'
    · have hx' : x % 2 = 0 := by omega
      have hodd : r.filter (fun x => x % 2 == 1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hy1
        have := hoe y (by simp [hy]) (by simpa using hy1) x (by simp) hx'
        have := hs.1 y hy
        omega
      have hev : r.filter (fun x => x % 2 == 0) = r := by
        rw [List.filter_eq_self]
        intro y hy
        have : ¬ (y % 2 = 1) := fun h => by
          have : y ∈ r.filter (fun x => x % 2 == 1) := List.mem_filter.2 ⟨hy, by simpa using h⟩
          rw [hodd] at this; simp at this
        simp; omega
      simp [hx', hodd, hev]

/-- Structure of an element of `Q_ed^ou(n)`: odd block `O` followed by even block `V`. -/
theorem Q_split {n : Nat} {l : List Nat} (h : IsQ_ed_ou n l) :
    ∃ O V : List Nat, l = O ++ V ∧ (∀ x ∈ O, x % 2 = 1) ∧ (∀ x ∈ V, x % 2 = 0) ∧
      V.Pairwise (· > ·) := by
  obtain ⟨⟨hs, -, -⟩, -, hev, hoe⟩ := h
  refine ⟨_, _, odd_even_split hs hoe, ?_, ?_, hev⟩
  · intro x hx; simpa using (List.mem_filter.1 hx).2
  · intro x hx; simpa using (List.mem_filter.1 hx).2

theorem oddCount_split {O V : List Nat} (hO : ∀ x ∈ O, x % 2 = 1) (hV : ∀ x ∈ V, x % 2 = 0) :
    oddCount (O ++ V) = O.length := by
  unfold oddCount
  rw [List.filter_append, List.filter_eq_self.2 (fun x hx => by simp [hO x hx]),
    List.filter_eq_nil_iff.2 (fun x hx => by simp [hV x hx])]
  simp

theorem sum_odd_mod {l : List Nat} (h : ∀ x ∈ l, x % 2 = 1) : l.sum % 2 = l.length % 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp; omega

theorem sum_even_mod {l : List Nat} (h : ∀ x ∈ l, x % 2 = 0) : l.sum % 2 = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp; omega

theorem sum_half_odd {l : List Nat} (h : ∀ x ∈ l, x % 2 = 1) :
    2 * (l.map (· / 2)).sum + l.length = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp; omega

theorem sum_half_even {l : List Nat} (h : ∀ x ∈ l, x % 2 = 0) :
    2 * (l.map (· / 2)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp; omega

/-- Lemma 2.2, part 1: `E` maps `Q_ed^ou(2m)` into `A(m)`. -/
theorem E_admissible {m : Nat} {l : List Nat} (h : IsQ_ed_ou (2 * m) l) : Admissible m (E l) := by
  obtain ⟨O, V, rfl, hO, hV, hVs⟩ := Q_split h
  obtain ⟨⟨hs, hpos, hsum⟩, hge2, -, -⟩ := h
  have hpar : O.length % 2 = 0 := by
    have h1 := sum_odd_mod hO
    have h2 := sum_even_mod hV
    rw [List.sum_append] at hsum
    omega
  have hsO := sum_half_odd hO
  have hsV := sum_half_even hV
  rw [List.sum_append] at hsum
  unfold E Admissible IsPartition
  simp only [oddCount_split hO hV]
  have h2j : 2 * (O.length / 2) = O.length := by omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]; exact hs.imp (fun hab => Nat.div_le_div_right hab)
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := hge2 y hy; omega
  · rw [List.map_append, List.sum_append]; omega
  · omega
  · simp; omega
  · rw [h2j, List.map_append, List.drop_left' (by simp), List.pairwise_map]
    exact hVs.imp_of_mem (fun ha hb hab => by have := hV _ ha; have := hV _ hb; omega)

/-- Lemma 2.2, part 2: `D ∘ E = id` on `Q_ed^ou(2m)`. -/
theorem D_E {m : Nat} {l : List Nat} (h : IsQ_ed_ou (2 * m) l) : D (E l) = l := by
  obtain ⟨O, V, rfl, hO, hV, -⟩ := Q_split h
  obtain ⟨⟨-, -, hsum⟩, -, -, -⟩ := h
  have hpar : O.length % 2 = 0 := by
    have h1 := sum_odd_mod hO
    have h2 := sum_even_mod hV
    rw [List.sum_append] at hsum
    omega
  have h2j : 2 * (O.length / 2) = O.length := by omega
  unfold D E
  simp only [oddCount_split hO hV, h2j, List.map_append]
  rw [List.take_left' (by simp), List.drop_left' (by simp), List.map_map, List.map_map]
  rw [map_eq_self_of (fun x hx => by have := hO x hx; simp only [Function.comp]; omega),
    map_eq_self_of (fun x hx => by have := hV x hx; simp only [Function.comp]; omega)]

/-- `E` is injective on `Q_ed^ou(2m)`. -/
theorem E_inj {m : Nat} {l l' : List Nat} (h : IsQ_ed_ou (2 * m) l) (h' : IsQ_ed_ou (2 * m) l')
    (he : E l = E l') : l = l' := by
  rw [← D_E h, ← D_E h', he]

/-- Lemma 2.2, part 3: `D` maps `A(m)` into `Q_ed^ou(2m)` and `E ∘ D = id` on `A(m)`. -/
theorem D_mem_E_D {m : Nat} {p : List Nat × Nat} (h : Admissible m p) :
    IsQ_ed_ou (2 * m) (D p) ∧ E (D p) = p := by
  obtain ⟨μ0, j⟩ := p
  obtain ⟨⟨hs, hpos, hsum⟩, hjm, hlen, hstr⟩ := h
  simp only at hs hpos hsum hjm hlen hstr
  have hsplit := List.take_append_drop (2 * j) μ0
  have hs' := hs
  rw [← hsplit] at hs'
  obtain ⟨hT, hR, hTR⟩ := List.pairwise_append.1 hs'
  have hlenT : (μ0.take (2 * j)).length = 2 * j := by simp; omega
  have hposT : ∀ x ∈ μ0.take (2 * j), 1 ≤ x := fun x hx => hpos x (List.mem_of_mem_take hx)
  have hposR : ∀ x ∈ μ0.drop (2 * j), 1 ≤ x := fun x hx => hpos x (List.mem_of_mem_drop hx)
  have hfo : ((μ0.take (2 * j)).map (2 * · + 1)).filter (fun x => x % 2 == 0) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp only [List.mem_map] at hx
    obtain ⟨a, -, rfl⟩ := hx; simp
  have hfe : ((μ0.drop (2 * j)).map (2 * ·)).filter (fun x => x % 2 == 0) =
      (μ0.drop (2 * j)).map (2 * ·) := by
    rw [List.filter_eq_self]; intro x hx; simp only [List.mem_map] at hx
    obtain ⟨a, -, rfl⟩ := hx; simp
  unfold D
  simp only
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨hT.imp (fun h => by omega), hR.imp (fun h => by omega), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have := hTR a' ha' b' hb'; omega
  · intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨a, -, rfl⟩ | ⟨a, ha, rfl⟩
    · omega
    · have := hposR a ha; omega
  · rw [List.sum_append, sum_map_double_succ, sum_map_double, hlenT]
    have := sum_take_add_sum_drop (2 * j) μ0
    omega
  · intro x hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have := hposT a ha; omega
    · have := hposR a ha; omega
  · rw [List.filter_append, hfo, hfe, List.nil_append, List.pairwise_map]
    exact hstr.imp (fun h => by omega)
  · intro o ho h1 e he h2
    simp only [List.mem_append, List.mem_map] at ho he
    rcases ho with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rcases he with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · omega
      · have := hTR a ha b hb; omega
    · omega
  · unfold E oddCount
    have hfo' : ((μ0.take (2 * j)).map (2 * · + 1) ++ (μ0.drop (2 * j)).map (2 * ·)).filter
        (fun x => x % 2 == 1) = (μ0.take (2 * j)).map (2 * · + 1) := by
      rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
      · intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, -, rfl⟩ := hx; simp
      · intro x hx; simp only [List.mem_map] at hx; obtain ⟨a, -, rfl⟩ := hx; simp
    rw [hfo', List.map_append, map_half_double_succ, map_half_double, hsplit]
    simp only [List.length_map, hlenT, Prod.mk.injEq, true_and]
    omega

end C10
