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

/-!
# Generic lemmas about lists of naturals (Lean 4 core only)
-/

namespace C10

/-- Insertion into a weakly decreasing list. -/
def insDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: l => if a ≤ x then x :: a :: l else a :: insDesc x l

/-- Insertion sort into weakly decreasing order (used to realise multiset union). -/
def sortDesc : List Nat → List Nat
  | [] => []
  | a :: l => insDesc a (sortDesc l)

theorem insDesc_perm (x : Nat) (l : List Nat) : (insDesc x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insDesc]
  | cons a t ih =>
    unfold insDesc
    split
    · exact List.Perm.refl _
    · exact ((ih.cons a).trans (List.Perm.swap x a t))

theorem insDesc_sorted (x : Nat) (l : List Nat) (h : l.Pairwise (· ≥ ·)) :
    (insDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insDesc]
  | cons a t ih =>
    unfold insDesc
    rw [List.pairwise_cons] at h
    split
    · rename_i hax
      refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 h⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hax
      · have := h.1 y hy; omega
    · rename_i hax
      refine List.pairwise_cons.2 ⟨?_, ih h.2⟩
      intro y hy
      rw [(insDesc_perm x t).mem_iff] at hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · exact h.1 y hy

theorem sortDesc_perm (l : List Nat) : (sortDesc l).Perm l := by
  induction l with
  | nil => simp [sortDesc]
  | cons a t ih => exact (insDesc_perm a _).trans (ih.cons a)

theorem sortDesc_sorted (l : List Nat) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [sortDesc]
  | cons a t ih => exact insDesc_sorted a _ ih

/-- Two weakly decreasing lists that are permutations of each other are equal. -/
theorem eq_of_perm_of_sorted {l₁ l₂ : List Nat} (h₁ : l₁.Pairwise (· ≥ ·))
    (h₂ : l₂.Pairwise (· ≥ ·)) (hp : l₁.Perm l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.Perm.nil_eq hp)
  | cons a t ih =>
    cases l₂ with
    | nil => exact absurd hp.length_eq (by simp)
    | cons b u =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: u := hp.mem_iff.1 (by simp)
        have hb : b ∈ a :: t := hp.symm.mem_iff.1 (by simp)
        simp only [List.mem_cons] at ha hb
        rcases ha with ha | ha
        · exact ha
        · rcases hb with hb | hb
          · exact hb.symm
          · have := h₁.1 b hb; have := h₂.1 a ha; omega
      subst hab
      rw [ih h₁.2 h₂.2 (List.Perm.cons_inv hp)]

theorem count_le_one_of_strict {l : List Nat} (h : l.Pairwise (· > ·)) (x : Nat) :
    l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    rw [List.count_cons]
    by_cases hax : a = x
    · subst hax
      have : t.count a = 0 := List.count_eq_zero.2 (fun hm => by have := h.1 a hm; omega)
      simp [this]
    · have := ih h.2
      simp [hax]; omega

/-- In a weakly decreasing list, a value occurring twice occurs in two adjacent positions. -/
theorem exists_adj_of_count {l : List Nat} (h : l.Pairwise (· ≥ ·)) {x : Nat}
    (hc : 2 ≤ l.count x) : ∃ a b, l = a ++ x :: x :: b := by
  induction l with
  | nil => simp at hc
  | cons y r ih =>
    rw [List.pairwise_cons] at h
    by_cases hr : 2 ≤ r.count x
    · obtain ⟨a, b, rfl⟩ := ih h.2 hr
      exact ⟨y :: a, b, rfl⟩
    · rw [List.count_cons] at hc
      have hyx : y = x := by
        by_cases hyx : y = x
        · exact hyx
        · simp [hyx] at hc; omega
      subst hyx
      have hm : y ∈ r := List.count_pos_iff.1 (by
        simp only [BEq.rfl, ite_true] at hc; omega)
      cases r with
      | nil => simp at hm
      | cons w r' =>
        have hw := h.1 w (by simp)
        have h2 := List.pairwise_cons.1 h.2
        simp only [List.mem_cons] at hm
        have : w = y := by
          rcases hm with hm | hm
          · exact hm.symm
          · have := h2.1 y hm; omega
        subst this
        exact ⟨[], r', rfl⟩

/-- In a weakly decreasing list whose minimum `x` occurs at least twice,
the last two entries are both `x`. -/
theorem exists_last_two {l : List Nat} (h : l.Pairwise (· ≥ ·)) {x : Nat}
    (hmin : ∀ y ∈ l, x ≤ y) (hc : 2 ≤ l.count x) : ∃ a, l = a ++ [x, x] := by
  induction l with
  | nil => simp at hc
  | cons y r ih =>
    rw [List.pairwise_cons] at h
    by_cases hr : 2 ≤ r.count x
    · obtain ⟨a, rfl⟩ := ih h.2 (fun z hz => hmin z (by simp [hz])) hr
      exact ⟨y :: a, rfl⟩
    · rw [List.count_cons] at hc
      have hyx : y = x := by
        by_cases hyx : y = x
        · exact hyx
        · simp [hyx] at hc; omega
      subst hyx
      have hall : ∀ z ∈ r, y = z := fun z hz => by
        have := h.1 z hz; have := hmin z (by simp [hz]); omega
      have hlen : r.count y = r.length := List.count_eq_length.2 hall
      have h1 : r.count y = 1 := by
        simp only [BEq.rfl, ite_true] at hc; omega
      cases r with
      | nil => simp at h1
      | cons w r' =>
        cases r' with
        | cons _ _ => simp at hlen; omega
        | nil =>
          have := hall w (by simp)
          subst this
          exact ⟨[], rfl⟩

/-- The minimum of a weakly decreasing list survives any proper `drop`. -/
theorem min_mem_drop {l : List Nat} (h : l.Pairwise (· ≥ ·)) {x : Nat}
    (hmin : ∀ y ∈ l, x ≤ y) (hx : x ∈ l) {t : Nat} (ht : t < l.length) : x ∈ l.drop t := by
  have hsplit := List.take_append_drop t l
  rw [← hsplit] at hx h
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨b, hb⟩ : ∃ b, b ∈ l.drop t := by
      cases hd : l.drop t with
      | nil => have := congrArg List.length hd; simp at this; omega
      | cons b _ => exact ⟨b, by simp⟩
    have h1 := (List.pairwise_append.1 h).2.2 x hx b hb
    have h2 := hmin b (List.mem_of_mem_drop hb)
    have : x = b := by omega
    subst this; exact hb
  · exact hx

theorem sum_map_pred {l : List Nat} (h : ∀ x ∈ l, 1 ≤ x) :
    (l.map (· - 1)).sum + l.length = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp; omega

theorem map_pred_inj {a b : List Nat} (ha : ∀ x ∈ a, 1 ≤ x) (hb : ∀ x ∈ b, 1 ≤ x)
    (h : a.map (· - 1) = b.map (· - 1)) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x t ih =>
    cases b with
    | nil => simp at h
    | cons y u =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hx := ha x (by simp)
      have hy := hb y (by simp)
      have := ih (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) h.2
      rw [this]; congr 1; omega

theorem sum_replicate' (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega

/-- A map that is injective on the members of a duplicate-free list keeps it duplicate-free. -/
theorem nodup_map_of_injOn {f : List Nat → List Nat} {l : List (List Nat)} (hn : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact hn.imp_of_mem (fun ha hb hab hfab => hab (hf _ ha _ hb hfab))

theorem sum_take_add_sum_drop (n : Nat) (l : List Nat) :
    (l.take n).sum + (l.drop n).sum = l.sum := by
  have h2 := congrArg List.sum (List.take_append_drop n l)
  rw [List.sum_append] at h2; exact h2

theorem sum_map_double (l : List Nat) : (l.map (2 * ·)).sum = 2 * l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp at ih ⊢; omega

theorem sum_map_double_succ (l : List Nat) :
    (l.map (2 * · + 1)).sum = 2 * l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp at ih ⊢; omega

theorem map_eq_self_of {f : Nat → Nat} {l : List Nat} (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem map_half_double (l : List Nat) : (l.map (2 * ·)).map (· / 2) = l := by
  rw [List.map_map]; exact map_eq_self_of (fun x _ => by simp only [Function.comp]; omega)

theorem map_half_double_succ (l : List Nat) : (l.map (2 * · + 1)).map (· / 2) = l := by
  rw [List.map_map]; exact map_eq_self_of (fun x _ => by simp only [Function.comp]; omega)

/-- If `l₁` is duplicate-free, `l₁ ⊆ l₂`, and some `x ∈ l₂` is missing from `l₁`,
then `l₁` is strictly shorter than `l₂`. -/
theorem length_lt_of_subset_of_missing {l₁ l₂ : List (List Nat)} (hn : l₁.Nodup)
    (hs : l₁ ⊆ l₂) {x : List Nat} (hx : x ∈ l₂) (hx' : x ∉ l₁) : l₁.length < l₂.length := by
  have hs' : l₁ ⊆ l₂.erase x := by
    intro y hy
    have hne : y ≠ x := fun h => hx' (h ▸ hy)
    exact (List.mem_erase_of_ne hne).2 (hs hy)
  have := hn.length_le_of_subset hs'
  rw [List.length_erase_of_mem hx] at this
  have : 0 < l₂.length := List.length_pos_of_mem hx
  omega

end C10
