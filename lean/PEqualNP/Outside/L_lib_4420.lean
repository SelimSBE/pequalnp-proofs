import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4420 : (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  intro bit InHull hull rel
  have hrel : rel = ∅ := by
    ext p
    simp [rel]
  have hhull : hull 2 rel = ∅ := by
    ext x
    simp only [hull, InHull, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨c, hc, -⟩
    rw [hrel, Finset.sum_empty] at hc
    exact absurd hc (by decide)
  rw [hhull]
  exact hrel
