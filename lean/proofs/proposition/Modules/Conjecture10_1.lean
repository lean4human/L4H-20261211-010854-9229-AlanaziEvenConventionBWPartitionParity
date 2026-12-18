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
import Conjecture10_1.Encoding
import Conjecture10_1.BaseMap
import Conjecture10_1.Rules
import Conjecture10_1.Theta

/-!
# Conjecture 10.1, inequality (10.1), of arXiv:2611.38934v1 (Convention BW)

For every even `n = 2m > 6`, `q_od^eu(n) > q_ed^ou(n)`.

The definitions `IsPartition`, `IsQ_ed_ou`, `IsQ_od_eu`, `allPartitions`, `Q_ed_ou_list`,
`Q_od_eu_list` and the enumerator facts `mem_Q_ed_ou_list`, `nodup_Q_ed_ou_list`,
`mem_Q_od_eu_list`, `nodup_Q_od_eu_list` are in `Conjecture10_1/Defs.lean`.
The injection `Theta` and the facts `Theta_mem`, `Theta_inj`, `Theta_ne_witness`,
`witness_mem` are in `Conjecture10_1/Theta.lean`:

* `Encoding.lean` — Lemma 2.2 (`E`, `D`, admissible pairs `A(m)`);
* `BaseMap.lean`  — `β`, `W(m)`, Lemma 3.1, `S(m)`, Lemma 3.3;
* `Rules.lean`    — facts F1–F3 and rules 0, 1, A, B with their signatures;
* `Theta.lean`    — `Θ`, injectivity, and the missing element `(2m-3, 3)`.
-/

/-- **Conjecture 10.1 (10.1)**: for every `m ≥ 4`, `q_ed^ou(2m) < q_od^eu(2m)`. -/
theorem conjecture_10_1 (m : Nat) (hm : m ≥ 4) :
    (Q_ed_ou_list (2 * m)).length < (Q_od_eu_list (2 * m)).length := by
  have hnodup : ((Q_ed_ou_list (2 * m)).map Theta).Nodup :=
    C10.nodup_map_of_injOn (nodup_Q_ed_ou_list _) (fun x hx y hy hxy =>
      Theta_inj (mem_Q_ed_ou_list.1 hx) (mem_Q_ed_ou_list.1 hy) hxy)
  have hsub : (Q_ed_ou_list (2 * m)).map Theta ⊆ Q_od_eu_list (2 * m) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact mem_Q_od_eu_list.2 (Theta_mem (mem_Q_ed_ou_list.1 hx))
  have hw : [2 * m - 3, 3] ∈ Q_od_eu_list (2 * m) := mem_Q_od_eu_list.2 (witness_mem hm)
  have hw' : [2 * m - 3, 3] ∉ (Q_ed_ou_list (2 * m)).map Theta := by
    intro hy
    obtain ⟨x, hx, hxw⟩ := List.mem_map.1 hy
    exact Theta_ne_witness hm (mem_Q_ed_ou_list.1 hx) hxw
  have := C10.length_lt_of_subset_of_missing hnodup hsub hw hw'
  rwa [List.length_map] at this
