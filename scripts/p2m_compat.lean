-- Compatibility shims: lemmas in QED's Mathlib (Lean v4.36) that Prove2Me's older environment lacks.
theorem ite_eq_left {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := if_neg h
