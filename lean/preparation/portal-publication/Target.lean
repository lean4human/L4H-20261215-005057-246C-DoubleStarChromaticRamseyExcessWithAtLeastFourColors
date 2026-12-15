import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (t a b n : Nat),
    let Coloring := { color : Fin n → Fin n → Fin t // ∀ x y, color x y = color y x }
    let hasStar (color : Coloring) : Prop :=
      ∃ (omitted : Fin t) (place : Option (Fin (b + 1)) ↪ Fin n),
        ∀ leaf : Fin (b + 1), color.val (place none) (place (some leaf)) ≠ omitted
    let hasDoubleStar (color : Coloring) : Prop :=
      ∃ (omitted : Fin t) (place : (Bool ⊕ (Fin a ⊕ Fin b)) ↪ Fin n),
        let smallCenter := place (Sum.inl false)
        let largeCenter := place (Sum.inl true)
        color.val smallCenter largeCenter ≠ omitted ∧
          (∀ leaf : Fin a, color.val smallCenter (place (Sum.inr (Sum.inl leaf))) ≠ omitted) ∧
          (∀ leaf : Fin b, color.val largeCenter (place (Sum.inr (Sum.inr leaf))) ≠ omitted)
    4 ≤ t ∧ 1 ≤ a ∧ a ≤ b ∧ a + b + 2 ≤ n ∧
      (∀ color : Coloring, hasStar color) ∧
      (∃ color : Coloring, ¬ hasDoubleStar color)
