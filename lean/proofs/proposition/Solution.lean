import Target
import N8DenominatorOrder

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨f, p, hf, hfac, hp⟩ := h 6 (by decide)
  have h_lower := PRDenominator.denominator_six_rootMultiplicity_at_two_ge_eight hf
  have h_upper := PRDenominator.conjectured_denominator_six_rootMultiplicity_le_five
    hf.1.ne_zero hfac hp.2
  omega
