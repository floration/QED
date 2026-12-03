import Mathlib.Logic.Equiv.Fin.Rotate
import Solutions.QEDE060.PairingBuckets
import Solutions.QEDE060.RainbowCoefficient

/-!
# Counting pairings over a fixed balanced colour partition

Use three labelled classes, each containing the same number of
vertices. A local slot choice records the half-edges whose mates are
in the following colour class. Opposite tags identify the required
bijections across each of the three class pairs.
-/

namespace OpenProblems.QEDE060

open scoped Nat
open Polynomial

namespace Rainbow

abbrev HalfEdge (m : ℕ) := Fin 3 × Fin (2 * m) × Fin 5
abbrev Choices (m : ℕ) := Fin 3 → Fin (2 * m) → ↥rainbowChoices

private abbrev next : Equiv.Perm (Fin 3) := finRotate 3

/-- The number of clockwise stubs of a given colour. -/
def weight {m : ℕ} (a : Choices m) (colour : Fin 3) : ℕ :=
  ∑ v, (a colour v).val.card

/-- Half-edge direction and the unordered pair of colours it is to join. -/
def tag {m : ℕ} (a : Choices m) (x : HalfEdge m) : Fin 3 ⊕ Fin 3 :=
  if x.2.2 ∈ (a x.1 x.2.1).val then .inl x.1 else .inr (next.symm x.1)

private theorem leftTag_spec {m : ℕ} {a : Choices m} {x : HalfEdge m} {c : Fin 3}
    (hx : tag a x = .inl c) : x.1 = c ∧ x.2.2 ∈ (a c x.2.1).val := by
  by_cases h : x.2.2 ∈ (a x.1 x.2.1).val
  · have hc : x.1 = c := by simpa [tag,h] using hx
    exact ⟨hc, hc ▸ h⟩
  · simp [tag,h] at hx

private theorem rightTag_spec {m : ℕ} {a : Choices m} {x : HalfEdge m} {c : Fin 3}
    (hx : tag a x = .inr c) : x.1 = next c ∧ x.2.2 ∉ (a (next c) x.2.1).val := by
  by_cases h : x.2.2 ∈ (a x.1 x.2.1).val
  · simp [tag,h] at hx
  · have hj : next.symm x.1 = c := by simpa [tag,h] using hx
    have hc : x.1 = next c := by
      simpa only [Equiv.apply_symm_apply] using congrArg next hj
    exact ⟨hc, hc ▸ h⟩

private def leftBucketEquiv {m : ℕ} (a : Choices m) (c : Fin 3) :
    PerfectPairing.Bucket (tag a) (.inl c) ≃
      (Σ v : Fin (2 * m), ↥(a c v).val) where
  toFun x := ⟨x.val.2.1, ⟨x.val.2.2, (leftTag_spec x.property).2⟩⟩
  invFun x := ⟨(c,x.1,x.2.val), by simp [tag,x.2.property]⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (leftTag_spec x.property).1.symm rfl
  right_inv _ := rfl

private def rightBucketEquiv {m : ℕ} (a : Choices m) (c : Fin 3) :
    PerfectPairing.Bucket (tag a) (.inr c) ≃
      (Σ v : Fin (2 * m), {b : Fin 5 // b ∉ (a (next c) v).val}) where
  toFun x := ⟨x.val.2.1, ⟨x.val.2.2, (rightTag_spec x.property).2⟩⟩
  invFun x := ⟨(next c,x.1,x.2.val), by
    change (if x.2.val ∈ (a (next c) x.1).val then Sum.inl (next c)
      else Sum.inr (next.symm (next c))) = Sum.inr c
    rw [if_neg x.2.property, Equiv.symm_apply_apply]⟩
  left_inv x := by
    apply Subtype.ext
    exact Prod.ext (rightTag_spec x.property).1.symm rfl
  right_inv _ := rfl

/-- A left bucket consists precisely of the marked slots of that colour. -/
theorem ncard_leftBucket {m : ℕ} (a : Choices m) (c : Fin 3) :
    Nat.card (PerfectPairing.Bucket (tag a) (.inl c)) = weight a c := by
  classical
  rw [Nat.card_congr (leftBucketEquiv a c), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [weight]

/-- A right bucket consists of the unmarked slots of the following colour. -/
theorem ncard_rightBucket {m : ℕ} (a : Choices m) (c : Fin 3) :
    Nat.card (PerfectPairing.Bucket (tag a) (.inr c)) + weight a (next c) = 10 * m := by
  classical
  rw [Nat.card_congr (rightBucketEquiv a c), Nat.card_eq_fintype_card, Fintype.card_sigma,
    weight, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin (2 * m), (5 : ℕ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      let s := (a (next c) v).val
      have hs : s.card ≤ 5 := by simpa using Finset.card_le_univ s
      change Fintype.card {b : Fin 5 // b ∉ s} + s.card = 5
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      exact Nat.sub_add_cancel hs
    _ = _ := by simp; omega

/-- The slot assignments for one balanced class. -/
abbrev BalancedClass (m : ℕ) :=
  {a : Fin (2 * m) → ↥rainbowChoices // ∑ v, (a v).val.card = 5 * m}

/-- The slot assignments for all three balanced classes. -/
abbrev BalancedAssignment (m : ℕ) := Fin 3 → BalancedClass m

private theorem fixedAssignment_count {m : ℕ} (a : BalancedAssignment m) :
    Nat.card (PerfectPairing.Tagged (tag fun c => (a c).val)) = ((5 * m)!)^3 := by
  rw [PerfectPairing.card_tagged_eq_prod_factorial _ (fun _ => 5 * m)]
  · simp
  · intro c
    rw [ncard_leftBucket]
    exact (a c).property
  · intro c
    have h := ncard_rightBucket (fun c => (a c).val) c
    have hweight : weight (fun c => (a c).val) (next c) = 5 * m := (a (next c)).property
    omega

/-- Count balanced assignments together with their compatible configurations. -/
theorem card_balanced_tagged (m : ℕ) :
    Nat.card (Σ a : BalancedAssignment m, PerfectPairing.Tagged (tag fun c => (a c).val)) =
      (Nat.card (BalancedClass m))^3 * ((5 * m)!)^3 := by
  classical
  let (a : BalancedAssignment m) : Fintype (PerfectPairing.Tagged (tag fun c => (a c).val)) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, fixedAssignment_count]
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]


private theorem next_zero : next 0 = 1 := by decide
private theorem next_one : next 1 = 2 := by decide
private theorem next_two : next 2 = 0 := by decide

/-- Pairing reciprocity forces the clockwise stub count in each balanced class. -/
theorem balanced_of_tagged {m : ℕ} {a : Choices m} (p : PerfectPairing.Tagged (tag a))
    (c : Fin 3) : weight a c = 5 * m := by
  have h (i : Fin 3) : weight a i + weight a (next i) = 10 * m := by
    rw [← ncard_leftBucket a i,
      Nat.card_congr (PerfectPairing.taggedEquivBucketBijections (tag a) p i)]
    exact ncard_rightBucket a i
  have h₀ : weight a 0 + weight a 1 = 10 * m := by simpa only [next_zero] using h 0
  have h₁ : weight a 1 + weight a 2 = 10 * m := by simpa only [next_one] using h 1
  have h₂ : weight a 2 + weight a 0 = 10 * m := by simpa only [next_two] using h 2
  fin_cases c
  · change weight a 0 = 5 * m
    omega
  · change weight a 1 = 5 * m
    omega
  · change weight a 2 = 5 * m
    omega

private theorem next_symm_ne_next (c : Fin 3) : next.symm c ≠ next c := by
  fin_cases c <;> decide

/-- Opposite tags mark exactly the half-edges directed to the following colour. -/
theorem mem_choices_iff_next_of_tag_swap {m : ℕ} {a : Choices m} (x y : HalfEdge m)
    (htag : tag a y = Sum.swap (tag a x)) :
    x.2.2 ∈ (a x.1 x.2.1).val ↔ y.1 = next x.1 := by
  by_cases hx : x.2.2 ∈ (a x.1 x.2.1).val
  · have hyTag : tag a y = Sum.inr x.1 := by
      simpa only [tag, if_pos hx, Sum.swap_inl] using htag
    by_cases hy : y.2.2 ∈ (a y.1 y.2.1).val
    · simp [tag,hy] at hyTag
    · have hcolour : next.symm y.1 = x.1 := by simpa [tag,hy] using hyTag
      have hyNext : y.1 = next x.1 := by
        simpa only [Equiv.apply_symm_apply] using congrArg next hcolour
      simp only [hx,hyNext]
  · have hyTag : tag a y = Sum.inl (next.symm x.1) := by
      simpa only [tag, if_neg hx, Sum.swap_inr] using htag
    by_cases hy : y.2.2 ∈ (a y.1 y.2.1).val
    · have hcolour : y.1 = next.symm x.1 := by simpa [tag,hy] using hyTag
      simp only [hx,hcolour,next_symm_ne_next]
    · simp [tag,hy] at hyTag

/-- A compatible tag marks exactly the half-edges directed to the following colour. -/
theorem mem_choices_iff_next {m : ℕ} {a : Choices m} (p : PerfectPairing.Tagged (tag a))
    (x : HalfEdge m) :
    x.2.2 ∈ (a x.1 x.2.1).val ↔ (p.val.val x).1 = next x.1 :=
  mem_choices_iff_next_of_tag_swap x (p.val.val x) (p.property x)

private theorem choice_unique {m : ℕ} {a b : Choices m} {p : PerfectPairing (HalfEdge m)}
    (ha : ∀ x, tag a (p.val x) = Sum.swap (tag a x))
    (hb : ∀ x, tag b (p.val x) = Sum.swap (tag b x)) :
    a = b := by
  funext c v
  apply Subtype.ext
  ext i
  exact (mem_choices_iff_next ⟨p,ha⟩ (c,v,i)).trans
    (mem_choices_iff_next ⟨p,hb⟩ (c,v,i)).symm

/-- Every mate has a different colour, and each vertex sees both other colours. -/
def LocallyRainbow {m : ℕ} (p : PerfectPairing (HalfEdge m)) : Prop :=
  (∀ x, (p.val x).1 = next x.1 ∨ (p.val x).1 = next.symm x.1) ∧
  ∀ c v, (∃ h : Fin 5, (p.val (c,v,h)).1 = next c) ∧
    (∃ h : Fin 5, (p.val (c,v,h)).1 = next.symm c)

private theorem colours_ne_self : ∀ c : Fin 3, next c ≠ c ∧ next.symm c ≠ c := by decide

private theorem other_colour : ∀ c j : Fin 3, j ≠ c → j = next c ∨ j = next.symm c := by decide

theorem locallyRainbow_iff_proper_all {m : ℕ} (p : PerfectPairing (HalfEdge m)) :
    LocallyRainbow p ↔ (∀ x, x.1 ≠ (p.val x).1) ∧
      ∀ (c : Fin 3) (v : Fin (2*m)) (j : Fin 3), j ≠ c →
        ∃ h : Fin 5, (p.val (c,v,h)).1 = j := by
  constructor
  · intro ⟨hproper,hrainbow⟩
    refine ⟨fun x => ?_, fun c v j hj => ?_⟩
    · obtain hf | hb := hproper x
      · rw [hf]
        exact (colours_ne_self x.1).1.symm
      · rw [hb]
        exact (colours_ne_self x.1).2.symm
    · rcases other_colour c j hj with h | h
      · rw [h]
        exact (hrainbow c v).1
      · rw [h]
        exact (hrainbow c v).2
  · intro ⟨hp,hr⟩
    exact ⟨fun x => other_colour x.1 (p.val x).1 (hp x).symm, fun c v =>
      ⟨hr c v _ (colours_ne_self c).1, hr c v _ (colours_ne_self c).2⟩⟩

private theorem mate_colour_prev {m : ℕ} {a : Choices m} (p : PerfectPairing.Tagged (tag a))
    (x : HalfEdge m) (hx : x.2.2 ∉ (a x.1 x.2.1).val) :
    (p.val.val x).1 = next.symm x.1 := by
  have htag : tag a (p.val.val x) = .inl (next.symm x.1) := by
    simpa only [tag, if_neg hx, Sum.swap_inr] using p.property x
  exact (leftTag_spec htag).1

theorem locallyRainbow_iff {m : ℕ} (p : PerfectPairing (HalfEdge m)) :
    LocallyRainbow p ↔ ∃ a : Choices m, ∀ x, tag a (p.val x) = Sum.swap (tag a x) := by
  constructor
  · intro ⟨hcolour, hrainbow⟩
    let slots (c : Fin 3) (v : Fin (2 * m)) : Finset (Fin 5) :=
      Finset.univ.filter fun h => (p.val (c,v,h)).1 = next c
    have hslots (x : HalfEdge m) : x.2.2 ∈ slots x.1 x.2.1 ↔ (p.val x).1 = next x.1 := by
      rcases x with ⟨c,v,h⟩
      simp [slots]
    let a : Choices m := fun c v => ⟨slots c v, (mem_rainbowChoices _).mpr (by
      obtain ⟨⟨h₁,hf⟩,⟨h₂,hb⟩⟩ := hrainbow c v
      have h₁mem : h₁ ∈ slots c v := (hslots (c,v,h₁)).mpr hf
      have h₂miss : h₂ ∉ slots c v := fun hm => next_symm_ne_next c
        (hb.symm.trans ((hslots (c,v,h₂)).mp hm))
      exact ⟨fun he => by rw [he] at h₁mem; exact Finset.notMem_empty _ h₁mem,
        fun he => h₂miss (he ▸ Finset.mem_univ h₂)⟩)⟩
    refine ⟨a, fun x => ?_⟩
    let y := p.val x
    have hy : p.val y = x := p.involutive x
    change tag a y = Sum.swap (tag a x)
    rcases hcolour x with hf | hb
    · have hxf : x.2.2 ∈ (a x.1 x.2.1).val := (hslots x).mpr hf
      have hback : next.symm y.1 = x.1 := by
        change y.1 = next x.1 at hf
        rw [hf, Equiv.symm_apply_apply]
      have hyb : y.2.2 ∉ (a y.1 y.2.1).val := by
        intro h
        have hwrong := (hslots y).mp h
        rw [hy, ← hback] at hwrong
        exact next_symm_ne_next _ hwrong
      simp only [tag, if_pos hxf, if_neg hyb, Sum.swap_inl, hback]
    · change y.1 = next.symm x.1 at hb
      have hxb : x.2.2 ∉ (a x.1 x.2.1).val := fun h => next_symm_ne_next _
        (hb.symm.trans ((hslots x).mp h))
      have hyf : y.2.2 ∈ (a y.1 y.2.1).val := (hslots y).mpr (by
        rw [hy, hb, Equiv.apply_symm_apply])
      rw [tag, if_pos hyf, tag, if_neg hxb, Sum.swap_inr, hb]
  · rintro ⟨a,ha⟩
    let q : PerfectPairing.Tagged (tag a) := ⟨p,ha⟩
    refine ⟨fun x => ?_, fun c v => ?_⟩
    · by_cases hx : x.2.2 ∈ (a x.1 x.2.1).val
      · exact Or.inl ((mem_choices_iff_next q x).mp hx)
      · exact Or.inr (mate_colour_prev q x hx)
    · obtain ⟨hne, hproper⟩ := (mem_rainbowChoices _).mp (a c v).property
      obtain ⟨h₁, hh₁⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hmiss : ∃ h, h ∉ (a c v).val := by
        by_contra hn
        push Not at hn
        exact hproper (Finset.eq_univ_of_forall hn)
      obtain ⟨h₂,hh₂⟩ := hmiss
      exact ⟨⟨h₁, (mem_choices_iff_next q (c,v,h₁)).mp hh₁⟩,
        ⟨h₂, mate_colour_prev q (c,v,h₂) hh₂⟩⟩

/-- A pairing compatible with at least one rainbow slot assignment. -/
abbrev CompatiblePairing (m : ℕ) :=
  {p : PerfectPairing (HalfEdge m) // ∃ a : Choices m, ∀ x, tag a (p.val x) = Sum.swap (tag a x)}

/-- A compatible pairing determines a unique balanced rainbow slot assignment. -/
noncomputable def assignmentEquiv (m : ℕ) :
    (Σ a : BalancedAssignment m, PerfectPairing.Tagged (tag fun c => (a c).val)) ≃
      CompatiblePairing m :=
  Equiv.ofBijective
    (fun z => ⟨z.2.val, fun c => (z.1 c).val, z.2.property⟩) (by
      constructor
      · rintro ⟨a,p⟩ ⟨b,q⟩ h
        have hp : p.val = q.val := congrArg Subtype.val h
        have ha : (fun c => (a c).val) = fun c => (b c).val :=
          choice_unique p.property (hp.symm ▸ q.property)
        have hab : a = b := by
          funext c
          exact Subtype.ext (congrFun ha c)
        subst b
        have hpq : p = q := Subtype.ext hp
        cases hpq
        rfl
      · rintro ⟨p,a,ha⟩
        let b : BalancedAssignment m := fun c => ⟨a c,balanced_of_tagged ⟨p,ha⟩ c⟩
        exact ⟨⟨b,⟨p,ha⟩⟩, Subtype.ext rfl⟩)

/-- The fixed-colouring factor in the exact first-moment enumeration. -/
theorem card_compatible (m : ℕ) :
    Nat.card (CompatiblePairing m) = (Nat.card (BalancedClass m))^3 * ((5 * m)!)^3 := by
  rw [← Nat.card_congr (assignmentEquiv m), card_balanced_tagged]

/-- The number of pairings compatible with a single labelled balanced colouring. -/
theorem ncard_locallyRainbow (m : ℕ) :
    {p : PerfectPairing (HalfEdge m) | LocallyRainbow p}.ncard =
      (Nat.card (BalancedClass m))^3 * ((5 * m)!)^3 := by
  have he : {p : PerfectPairing (HalfEdge m) | LocallyRainbow p} =
      {p | ∃ a : Choices m, ∀ x, tag a (p.val x) = Sum.swap (tag a x)} :=
    Set.ext locallyRainbow_iff
  rw [he, ← Nat.card_coe_set_eq]
  exact card_compatible m

/-- Exact fixed-colouring count in the coefficient notation of Díaz et al., Lemma 3.1. -/
theorem card_locallyRainbow (m : ℕ) :
    ({p : PerfectPairing (HalfEdge m) | LocallyRainbow p}.ncard : ℤ) =
      (((((X : ℤ[X]) + 1)^5 - X^5 - 1) ^ (2 * m)).coeff (5 * m))^3 *
        (((5 * m)! : ℤ)^3) := by
  have hcoef := rainbow_class_coefficient m
  rw [← Nat.card_coe_set_eq] at hcoef
  rw [ncard_locallyRainbow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hcoef]
  rfl

end Rainbow

end OpenProblems.QEDE060
