import CodingTheoryLib.Research.EAQECCFamily.Comparator.Theorem1Solution
import CodingTheoryLib.Research.EAQECCFamily.Comparator.Lemma2Solution

/-!
# Codes that satisfy the hypotheses of Theorem 1 and Lemma 2

The hypotheses of Theorem 1 hold for GF(3) and for GF(2) with an odd length, and
the codes that Theorem 1 gives satisfy the hypotheses of Lemma 2.  So neither
statement is vacuous.  This file is not part of the default target.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace EAQECCFamily.Examples

universe u

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- Theorem 1 over GF(3) with one tail coordinate, a code of length 7. -/
example : ∃ z₂ lam : ZMod 3, lam ≠ 0 ∧ 1 + z₂ ≠ 0 ∧
    Nonempty (NormalizerSideCertificate (ZMod 3) 1 z₂ lam) :=
  Comparator.theorem1_exact_goal (Or.inl (by simp [ZMod.card]))

/-- Theorem 1 over GF(2) with one tail coordinate, a code of length 5. -/
example : ∃ z₂ lam : ZMod 2, lam ≠ 0 ∧ 1 + z₂ ≠ 0 ∧
    Nonempty (NormalizerSideCertificate (ZMod 2) 1 z₂ lam) :=
  Comparator.theorem1_exact_goal (Or.inr ⟨by simp [ZMod.card], by rw [ZMod.card]; decide⟩)

/-- For every finite field with at least three elements, the code of Theorem 1
and its radical satisfy all hypotheses of Lemma 2. -/
theorem lemma2_hypotheses_of_theorem1
    (𝔽 : Type u) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (tail : ℕ) [NeZero tail]
    (hq : 3 ≤ Fintype.card 𝔽) :
    ∃ L R : Submodule 𝔽 (PauliVector 𝔽 (ClosedCoord 𝔽 tail)), R ≤ L ∧
      Module.finrank 𝔽 L = Module.finrank 𝔽 R + 2 ∧ 2 < Module.finrank 𝔽 R ∧
      ∀ v : L, v.1 ∉ R →
        Fintype.card (ClosedCoord 𝔽 tail) - 1 ≤ symplecticWeight v.1 := by
  obtain ⟨z₂, lam, -, -, ⟨cert⟩⟩ :=
    Comparator.theorem1_exact_goal (𝔽 := 𝔽) (tail := tail) (Or.inl hq)
  have hinj : Function.Injective (closedWordLinearMap (tail := tail) z₂ lam) :=
    cert.encodeInjective
  have hR : Module.finrank 𝔽
      ((closedRadicalCoefficients 𝔽).map (closedWordLinearMap (tail := tail) z₂ lam)) =
        Fintype.card 𝔽 := by
    rw [← cert.radicalFinrank]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm
  refine ⟨closedNormalizer (tail := tail) z₂ lam,
    (closedRadicalCoefficients 𝔽).map (closedWordLinearMap (tail := tail) z₂ lam),
    LinearMap.map_le_range, ?_, ?_, ?_⟩
  · rw [hR, cert.normalizerFinrank]
  · rw [hR]; omega
  · rintro ⟨_, c, rfl⟩ hv
    have hrad : ¬ cert.radical c := by
      intro hc
      have h := (cert.radicalIff c).mpr hc
      refine hv ⟨c, ⟨?_, ?_⟩, rfl⟩
      · have hb := h bCoeff
        rw [cert.gramFormula] at hb
        simpa [bCoeff, cert.deltaNonzero] using hb
      · have ha := h aCoeff
        rw [cert.gramFormula] at ha
        simpa [aCoeff, cert.deltaNonzero] using ha
    have hcard : Fintype.card (ClosedCoord 𝔽 tail) = 2 * Fintype.card 𝔽 + tail := by
      simp [ClosedCoord, mul_comm]
    rw [hcard]
    exact cert.distanceLower c hrad

/-- Lemma 2: its hypotheses hold together, for a code of length 7 over GF(3). -/
example : ∃ L R : Submodule (ZMod 3) (PauliVector (ZMod 3) (ClosedCoord (ZMod 3) 1)), R ≤ L ∧
    Module.finrank (ZMod 3) L = Module.finrank (ZMod 3) R + 2 ∧
    2 < Module.finrank (ZMod 3) R ∧
    ∀ v : L, v.1 ∉ R →
      Fintype.card (ClosedCoord (ZMod 3) 1) - 1 ≤ symplecticWeight v.1 :=
  lemma2_hypotheses_of_theorem1 (ZMod 3) 1 (by simp [ZMod.card])

end EAQECCFamily.Examples
