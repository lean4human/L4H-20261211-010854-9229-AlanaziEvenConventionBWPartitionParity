import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, Even n → 6 < n →
    let family (lowerParity : ℕ) (partition : Nat.Partition n) : Prop :=
      (1 ∉ partition.parts) ∧
      (partition.parts.filter (fun part => part % 2 = lowerParity)).Nodup ∧
      ∀ lower ∈ partition.parts, ∀ upper ∈ partition.parts,
        lower % 2 = lowerParity → upper % 2 = 1 - lowerParity → lower < upper
    Nat.card {partition : Nat.Partition n // family 0 partition} <
      Nat.card {partition : Nat.Partition n // family 1 partition}
