/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Process.HittingTime

/-!
# Hitting times

Characterization of `Function.hittingAfter f A t₀ = t`.
-/

@[expose] public section

namespace Function

variable {E ι : Type*} [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι]
  {f : ι → E} {A : Set E} {t₀ t : ι}

lemma hittingAfter_eq_coe_iff :
    hittingAfter f A t₀ = t ↔ t₀ ≤ t ∧ f t ∈ A ∧ ∀ s ∈ Set.Ico t₀ t, f s ∉ A := by
  constructor
  · intro h
    have h_le := start_le_hittingAfter f A t₀
    have h_mem := hittingAfter_mem_of_ne_top (f := f) (A := A) (t₀ := t₀) (by simp [h])
    rw [h] at h_le h_mem
    exact ⟨mod_cast h_le, h_mem,
      fun s hs ↦ notMem_of_lt_hittingAfter hs.1 (h ▸ mod_cast hs.2)⟩
  · rintro ⟨ht, hA, h⟩
    refine le_antisymm (hittingAfter_le_of_mem ht hA) (not_lt.1 fun hlt ↦ ?_)
    obtain ⟨s, hs, hsA⟩ := hittingAfter_lt_iff.1 hlt
    exact h s hs hsA

end Function
