import Solutions.QEDE060.CoverCheck

/-!
# Combining overlap cover certificates

Generated modules use explicit root grids to keep computations small. The
three checks in a join verify the vertex indices and the two child grids.
-/

namespace QEDE060

def tangentGridFromRows (references : Array (Array ℕ)) (potentials : Array ℤ) :
    TangentGrid :=
  ⟨fun p i => (references[tangentColourIndex p]!)[i.val]!,
    fun p => potentials[tangentColourIndex p]!⟩

def overlapGridFromRows (denominator : ℕ) (rows : Array (Array ℕ)) : OverlapGrid :=
  ⟨denominator, fun i j => (rows[i.val]!)[j.val]!⟩

def OverlapGrid.agrees (g h : OverlapGrid) : Bool :=
  decide (g.denominator = h.denominator ∧ ∀ i j, g.weights i j = h.weights i j)

theorem OverlapGrid.eq_of_agrees {g h : OverlapGrid} (hc : g.agrees h = true) : g = h := by
  have hh : g.denominator = h.denominator ∧ ∀ i j, g.weights i j = h.weights i j :=
    of_decide_eq_true hc
  have hw : g.weights = h.weights := funext fun i => funext (hh.2 i)
  cases g
  cases h
  congr
  exact hh.1

theorem kernelCoverJoin {g gl gr : OverlapGrid} {l r : CoverTree OverlapLeaf}
    {i j : Fin 5} (hij : i ≠ j) (hgl : (g.bisect i j).agrees gl = true)
    (hgr : (g.bisect j i).agrees gr = true)
    (hl : checkOverlapCover l gl = true) (hr : checkOverlapCover r gr = true) :
    checkOverlapCover (.split i j l r) g = true := by
  have hl' : checkOverlapCover l (g.bisect i j) = true :=
    (congrArg (checkOverlapCover l) (OverlapGrid.eq_of_agrees hgl)).trans hl
  have hr' : checkOverlapCover r (g.bisect j i) = true :=
    (congrArg (checkOverlapCover r) (OverlapGrid.eq_of_agrees hgr)).trans hr
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hij, Bool.and_eq_true_iff.mpr ⟨hl', hr'⟩⟩

end QEDE060
