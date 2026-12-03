import Solutions.QEDE060.MarkedSurgeryLimits
import Solutions.QEDE060.ResidueZero
import Solutions.QEDE060.ResidueTwo
import Solutions.QEDE060.ResidueFour

/-!
# The 3-colourability limit from the checked maximum certificate
-/

namespace OpenProblems.QEDE060

open _root_.QEDE060

/-- The finite overlap cover is the only input to the full 3-colourability limit. -/
theorem claim_of_checked_cover {tree : CoverTree OverlapLeaf}
    (hcover : checkOverlapCover tree initialOverlapGrid = true) : Claim :=
  claim_of_residue_limits (tendsto_col3Prob_mul_six_of_cover hcover)
    (tendsto_col3Prob_add_two_of_badFourMarked (tendsto_badFourMarked_of_cover hcover))
    (tendsto_col3Prob_add_four_of_badEightMarked (tendsto_badEightMarked_of_cover hcover))

end OpenProblems.QEDE060
