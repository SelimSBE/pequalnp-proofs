import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146904 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7812738666512280684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [11, 12]⟩], 13⟩,
    by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, fun x => ?_⟩
  have key : ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (⟨[⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [11, 12]⟩], 13⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn ![b0, b1, b2, b3, b4, b5]) =
        (7812738666512280684 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex ![b0, b1, b2, b3, b4, b5]) := by
    decide +kernel
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i; fin_cases i <;> rfl
  rw [hx]
  exact key _ _ _ _ _ _
