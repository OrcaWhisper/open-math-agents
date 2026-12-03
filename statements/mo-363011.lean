import Mathlib

/-!
# Irrationality and transcendence questions for powers involving the omega constant

Source: https://mathoverflow.net/questions/363011
Credit: @OrcaWhisper

The source asks about the arithmetic nature of each of i^(iΩ) and 2^Ω,
where Ω = W₀(1) for the principal Lambert W function. The main target
states the affirmative irrationality questions. The two transcendence
questions are also stated separately as propositions.
-/

namespace OMA.S_mo_363011

/-- The defining equation for Ω = W₀(1), which has a unique real solution. -/
def IsOmega (w : ℝ) : Prop := w * Real.exp w = 1

/-- The principal value of i^(i*w) as a real number, since log i = i*π/2. -/
noncomputable def principalIPow (w : ℝ) : ℝ := Real.exp (-(Real.pi * w) / 2)

/-- Is the principal value of i^(iΩ) transcendental over the rationals? -/
def firstTranscendenceQuestion : Prop :=
  ∀ w : ℝ, IsOmega w → Transcendental ℚ (principalIPow w)

/-- Is 2^Ω transcendental over the rationals? -/
def secondTranscendenceQuestion : Prop :=
  ∀ w : ℝ, IsOmega w → Transcendental ℚ ((2 : ℝ) ^ w)

theorem main :
    ∀ w : ℝ, IsOmega w → Irrational (principalIPow w) ∧ Irrational ((2 : ℝ) ^ w) := by
  sorry

end OMA.S_mo_363011
