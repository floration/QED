import Mathlib.Algebra.Polynomial.Inductions
import Solutions.QEDE060.ConcavityCoefficientData
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Solutions.QEDE060.PositiveDefinite
import Solutions.QEDE060.SpectrumData

/-!
# The polynomial certificate for the local covariance inequality

This is the coefficient check in the proof of QED-E060. Its evaluation
lemmas connect the finite computations over integers to real inequalities.
-/

namespace QEDE060

private abbrev Exponents := SpectrumData.Spectrum
private abbrev Term := Exponents × ℤ
private abbrev Terms := List Term

private def monomial (x : Fin 4 → ℝ) (e : Exponents) : ℝ :=
  x 0 ^ e.1 * x 1 ^ e.2.1 * x 2 ^ e.2.2.1 * x 3 ^ e.2.2.2

private def addExponents (a b : Exponents) : Exponents :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private theorem monomial_add (x : Fin 4 → ℝ) (a b : Exponents) :
    monomial x (addExponents a b) = monomial x a * monomial x b := by
  simp only [monomial, addExponents, pow_add]
  ring

private def termValue (x : Fin 4 → ℝ) (a : Term) : ℝ :=
  (a.2 : ℝ) * monomial x a.1

private def value (x : Fin 4 → ℝ) (p : Terms) : ℝ :=
  (p.map (termValue x)).sum

private theorem value_append (x : Fin 4 → ℝ) (p q : Terms) :
    value x (p ++ q) = value x p + value x q := by
  simp [value]

private def mulTerm (a b : Term) : Term :=
  (addExponents a.1 b.1, a.2 * b.2)

private theorem termValue_mul (x : Fin 4 → ℝ) (a b : Term) :
    termValue x (mulTerm a b) = termValue x a * termValue x b := by
  simp only [termValue, mulTerm, Int.cast_mul, monomial_add]
  ring

private theorem value_cons (x : Fin 4 → ℝ) (a : Term) (p : Terms) :
    value x (a :: p) = termValue x a + value x p := rfl

/- This expansion is used in the proof. The checker evaluates the compact
   expression by addition and multiplication of packed integers. -/
private def multiply (p q : Terms) : Terms :=
  (p.map (fun a => q.map (mulTerm a))).flatten

private theorem value_multiply_row (x : Fin 4 → ℝ) (a : Term) (q : Terms) :
    value x (q.map (mulTerm a)) = termValue x a * value x q := by
  induction q with
  | nil => simp [value]
  | cons b rest ih =>
    change termValue x (mulTerm a b) + value x (rest.map (mulTerm a)) =
      termValue x a * (termValue x b + value x rest)
    rw [termValue_mul, ih, mul_add]

private theorem value_multiply (x : Fin 4 → ℝ) (p q : Terms) :
    value x (multiply p q) = value x p * value x q := by
  unfold multiply
  induction p with
  | nil => simp [value]
  | cons a rest ih =>
    rw [List.map_cons, List.flatten_cons, value_append, ih, value_multiply_row]
    change _ = (termValue x a + value x rest) * _
    ring

private def scale (c : ℤ) (p : Terms) : Terms :=
  p.map fun a => (a.1, c * a.2)

private theorem value_scale (x : Fin 4 → ℝ) (c : ℤ) (p : Terms) :
    value x (scale c p) = (c : ℝ) * value x p := by
  induction p with
  | nil => simp [value, scale]
  | cons a rest ih =>
    change termValue x (a.1, c * a.2) + value x (scale c rest) =
      (c : ℝ) * (termValue x a + value x rest)
    rw [ih]
    simp only [termValue, Int.cast_mul]
    ring

private def weight (s : Exponents) : ℤ :=
  SpectrumData.weight s

private def coord (i : Fin 4) (s : Exponents) : ℤ :=
  SpectrumData.coord i s

private def terms (f : Exponents → ℤ) : Terms :=
  SpectrumData.spectra.map fun s => (s, weight s * f s)

/-- The partition polynomial of the 36 locally rainbow neighbourhood types. -/
noncomputable def partition (x : Fin 4 → ℝ) : ℝ :=
  value x (terms fun _ => 1)

/-- The unnormalized first moment of one spectrum coordinate. -/
noncomputable def firstMoment (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  value x (terms (coord i))

/-- The unnormalized second moment of two spectrum coordinates. -/
noncomputable def secondMoment (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  value x (terms fun s => coord i s * coord j s)

/-- A spectrum monomial over the reals. -/
noncomputable def SpectrumData.realMonomial (x : Fin 4 → ℝ) (s : SpectrumData.Spectrum) : ℝ :=
  x 0 ^ s.1 * x 1 ^ s.2.1 * x 2 ^ s.2.2.1 * x 3 ^ s.2.2.2

/-- Sum a natural weight times each spectrum monomial over the reals. -/
noncomputable def SpectrumData.evaluateReal
    (x : Fin 4 → ℝ) (f : SpectrumData.Spectrum → ℕ) : ℝ :=
  (SpectrumData.spectra.map fun s =>
    (SpectrumData.weight s : ℝ) * (f s : ℝ) * SpectrumData.realMonomial x s).sum

private theorem value_terms_cast (x : Fin 4 → ℝ) (f : Exponents → ℕ) :
    value x (terms fun s => (f s : ℤ)) = SpectrumData.evaluateReal x f := by
  simp only [value, terms, termValue, weight, SpectrumData.evaluateReal,
    SpectrumData.realMonomial, monomial, List.map_map, Function.comp_def, Int.cast_mul, Int.cast_natCast]

theorem partition_eq_evaluateReal (x : Fin 4 → ℝ) :
    partition x = SpectrumData.evaluateReal x (fun _ => 1) := by
  simpa only [partition, Nat.cast_one] using value_terms_cast x (fun _ => 1)

theorem firstMoment_eq_evaluateReal (x : Fin 4 → ℝ) (i : Fin 4) :
    firstMoment x i = SpectrumData.evaluateReal x (SpectrumData.coord i) :=
  value_terms_cast x (SpectrumData.coord i)

theorem secondMoment_eq_evaluateReal (x : Fin 4 → ℝ) (i j : Fin 4) :
    secondMoment x i j = SpectrumData.evaluateReal x (fun s => SpectrumData.coord i s * SpectrumData.coord j s) := by
  simpa only [secondMoment, coord, Nat.cast_mul] using
    value_terms_cast x (fun s => SpectrumData.coord i s * SpectrumData.coord j s)

private theorem spectrum_evaluate_cast (x : Fin 4 → ℕ) (f : Exponents → ℕ) :
    (SpectrumData.evaluate x f : ℝ) =
      value (fun j => (x j : ℝ)) (terms fun s => (f s : ℤ)) := by
  simp only [SpectrumData.evaluate, SpectrumData.monomial, value, terms, termValue,
    weight, monomial, Nat.cast_list_sum, List.map_map, Function.comp_def,
    Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_natCast]

theorem partitionNat_cast (x : Fin 4 → ℕ) :
    (partitionNat x : ℝ) = partition (fun j => (x j : ℝ)) := by
  simpa only [partitionNat, partition, Nat.cast_one] using
    spectrum_evaluate_cast x (fun _ => 1)

theorem firstMomentNat_cast (x : Fin 4 → ℕ) (i : Fin 4) :
    (firstMomentNat x i : ℝ) = firstMoment (fun j => (x j : ℝ)) i :=
  spectrum_evaluate_cast x (SpectrumData.coord i)

/-- The covariance comparison cleared of denominators, as in the certificate. -/
noncomputable def covarianceEntry (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  (if i = j then 10 else 0) * partition x * firstMoment x i -
    5 * partition x * secondMoment x i j + 3 * firstMoment x i * firstMoment x j

private def certifiedPositive (p : Terms) : Bool :=
  (p.all fun a => 0 ≤ a.2) && (p.any fun a => 0 < a.2)

private theorem value_pos (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i)
    (p : Terms) (h : certifiedPositive p = true) : 0 < value x p := by
  simp only [certifiedPositive, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  have monomial_pos (e : Exponents) : 0 < monomial x e :=
    mul_pos (mul_pos (mul_pos (pow_pos (hx 0) _) (pow_pos (hx 1) _))
      (pow_pos (hx 2) _)) (pow_pos (hx 3) _)
  have nonneg (a : Term) (ha : a ∈ p) : 0 ≤ termValue x a := by
    exact mul_nonneg (Int.cast_nonneg (h.1 a ha)) (monomial_pos a.1).le
  obtain ⟨a, ha, hp⟩ := h.2
  have positive : 0 < termValue x a := by
    exact mul_pos (Int.cast_pos.mpr hp) (monomial_pos a.1)
  unfold value
  have mem_value : termValue x a ∈ p.map (termValue x) := List.mem_map_of_mem ha
  exact positive.trans_le
    (List.single_le_sum (by simpa only [List.forall_mem_map] using nonneg) _ mem_value)

/- A coefficient with absolute value below the packing base cannot be a
   nonzero multiple of the base. Divide out X to check each coefficient. -/
private theorem polynomial_constant_eq_zero {b : ℤ} {p : Polynomial ℤ}
    (small : (p.coeff 0).natAbs < b.natAbs) (vanishes : p.eval b = 0) :
    p.coeff 0 = 0 := by
  have h := congrArg (Polynomial.eval b) (Polynomial.divX_mul_X_add p)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, vanishes] at h
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ small
  refine ⟨-(p.divX.eval b), ?_⟩
  rw [mul_neg, mul_comm b]
  omega

private theorem polynomial_eq_zero_of_small_eval {b : ℤ} (hb : b ≠ 0)
    {p : Polynomial ℤ} (small : ∀ i, (p.coeff i).natAbs < b.natAbs)
    (vanishes : p.eval b = 0) : p = 0 := by
  have coefficients : ∀ (i : ℕ) (q : Polynomial ℤ),
      (∀ j, (q.coeff j).natAbs < b.natAbs) → q.eval b = 0 → q.coeff i = 0 := by
    intro i
    induction i with
    | zero =>
      exact fun _ h hzero => polynomial_constant_eq_zero (h 0) hzero
    | succ i ih =>
      intro q hq hzero
      have coeff0 := polynomial_constant_eq_zero (hq 0) hzero
      have h := congrArg (Polynomial.eval b) (Polynomial.divX_mul_X_add q)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, hzero, coeff0, add_zero, mul_eq_zero, hb, or_false] at h
      rw [← Polynomial.coeff_divX]
      exact ih q.divX (fun j => by simpa only [Polynomial.coeff_divX] using hq (j + 1)) h
  ext i
  simpa only [Polynomial.coeff_zero] using coefficients i p small vanishes

private def exponentKey (a : Exponents) : ℕ := (a.1 * 21 + a.2.1) * 21 + a.2.2.1

private def exponentDegree (a : Exponents) : ℕ := a.1 + a.2.1 + a.2.2.1 + a.2.2.2

private def decodeExponent (n degree : ℕ) : Exponents :=
  let a := n / 21 / 21
  let b := n / 21 % 21
  let c := n % 21
  (a, b, c, degree - (a + b + c))

private theorem decodeExponent_key (a : Exponents) (d : ℕ)
    (hd : exponentDegree a = d) (hd' : d < 21) :
    decodeExponent (exponentKey a) d = a := by
  rcases a with ⟨a,b,c,e⟩
  simp only [exponentDegree] at hd
  have h1 : (((a * 21 + b) * 21 + c) / 21) / 21 = a := by omega
  have h2 : (((a * 21 + b) * 21 + c) / 21) % 21 = b := by omega
  have h3 : ((a * 21 + b) * 21 + c) % 21 = c := by omega
  simp only [decodeExponent, exponentKey, h1, h2, h3,
    Prod.mk.injEq, true_and]
  omega

private noncomputable def packedPoly : Terms → Polynomial ℤ
  | [] => 0
  | a :: p => Polynomial.monomial (exponentKey a.1) a.2 + packedPoly p

private def mass (p : Terms) : ℕ := (p.map fun a => a.2.natAbs).sum

private theorem packedPoly_coeff_le (p : Terms) (n : ℕ) :
    ((packedPoly p).coeff n).natAbs ≤ mass p := by
  induction p with
  | nil => simp [packedPoly, mass]
  | cons a p ih =>
    simp only [packedPoly, Polynomial.coeff_add, Polynomial.coeff_monomial, mass,
      List.map_cons, List.sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (by split <;> simp) ih)

private theorem packedPoly_eq (p q : Terms) (b : ℤ) (hb : b ≠ 0)
    (hsmall : mass p + mass q < b.natAbs)
    (he : (packedPoly p).eval b = (packedPoly q).eval b) : packedPoly p = packedPoly q := by
  apply sub_eq_zero.mp
  apply polynomial_eq_zero_of_small_eval hb
  · intro j
    rw [Polynomial.coeff_sub, sub_eq_add_neg]
    exact ((Int.natAbs_add_le _ _).trans (by
      rw [Int.natAbs_neg]
      exact Nat.add_le_add (packedPoly_coeff_le p j) (packedPoly_coeff_le q j))).trans_lt hsmall
  · exact (Polynomial.eval_sub _ _ _).trans (sub_eq_zero.mpr he)

private noncomputable def unpackValue (x : Fin 4 → ℝ) (degree : ℕ) (p : Polynomial ℤ) : ℝ :=
  p.sum (fun i a => (a : ℝ) * monomial x (decodeExponent i degree))

private theorem value_eq_unpackValue (x : Fin 4 → ℝ) (d : ℕ) (p : Terms)
    (hd' : d < 21) (hd : ∀ a ∈ p, exponentDegree a.1 = d) :
    value x p = unpackValue x d (packedPoly p) := by
  induction p with
  | nil => simp [value, unpackValue, packedPoly]
  | cons a p ih =>
    rw [value_cons, packedPoly, unpackValue, Polynomial.sum_add_index _ _ _
      (fun _ => by simp) (fun _ _ _ => by simp only [Int.cast_add, add_mul])]
    rw [Polynomial.sum_monomial_index _ _ (by simp)]
    rw [decodeExponent_key a.1 d (hd a (List.mem_cons_self)) hd']
    rw [ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))]
    rfl

private theorem exponentKey_add (a b : Exponents) :
    exponentKey (addExponents a b) = exponentKey a + exponentKey b := by
  simp only [exponentKey, addExponents]
  omega

private theorem packedPoly_append (p q : Terms) :
    packedPoly (p ++ q) = packedPoly p + packedPoly q := by
  induction p with
  | nil => simp [packedPoly]
  | cons a p ih => simp only [List.cons_append, packedPoly, ih, add_assoc]

private theorem packedPoly_row (a : Term) (q : Terms) :
    packedPoly (q.map (mulTerm a)) =
      Polynomial.monomial (exponentKey a.1) a.2 * packedPoly q := by
  induction q with
  | nil => simp [packedPoly]
  | cons b q ih =>
    simp only [List.map_cons, packedPoly, ih, mul_add, Polynomial.monomial_mul_monomial,
      mulTerm, exponentKey_add]

private theorem packedPoly_multiply (p q : Terms) :
    packedPoly (multiply p q) = packedPoly p * packedPoly q := by
  unfold multiply
  induction p with
  | nil => simp [packedPoly]
  | cons a p ih =>
    simp only [List.map_cons, List.flatten_cons, packedPoly_append, packedPoly_row, ih,
      packedPoly, add_mul]

private theorem packedPoly_scale (c : ℤ) (p : Terms) :
    packedPoly (scale c p) = Polynomial.C c * packedPoly p := by
  induction p with
  | nil => simp [packedPoly, scale]
  | cons a p ih =>
    change Polynomial.monomial (exponentKey a.1) (c * a.2) + packedPoly (scale c p) = _
    rw [ih, packedPoly, mul_add, Polynomial.C_mul_monomial]

private theorem mass_append (p q : Terms) : mass (p ++ q) = mass p + mass q := by
  simp [mass]

private theorem mass_scale (c : ℤ) (p : Terms) : mass (scale c p) = c.natAbs * mass p := by
  induction p with
  | nil => simp [mass, scale]
  | cons a p ih =>
    change (c * a.2).natAbs + mass (scale c p) = c.natAbs * (a.2.natAbs + mass p)
    rw [ih, Int.natAbs_mul, Nat.mul_add]

private theorem mass_row (a : Term) (q : Terms) :
    mass (q.map (mulTerm a)) = a.2.natAbs * mass q := by
  induction q with
  | nil => simp [mass]
  | cons b q ih =>
    change (a.2 * b.2).natAbs + mass (q.map (mulTerm a)) = a.2.natAbs * (b.2.natAbs + mass q)
    rw [ih, Int.natAbs_mul, Nat.mul_add]

private theorem mass_multiply (p q : Terms) : mass (multiply p q) = mass p * mass q := by
  unfold multiply
  induction p with
  | nil => simp [mass]
  | cons a p ih =>
    simp only [List.map_cons, List.flatten_cons, mass_append, mass_row, ih]
    change _ = (a.2.natAbs + mass p) * mass q
    rw [Nat.add_mul]

private def homogeneous (p : Terms) (d : ℕ) : Prop := ∀ a ∈ p, exponentDegree a.1 = d

private theorem homogeneous_append {p q : Terms} {d : ℕ}
    (hp : homogeneous p d) (hq : homogeneous q d) : homogeneous (p ++ q) d := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hp a ha
  · exact hq a ha

private theorem homogeneous_scale (c : ℤ) {p : Terms} {d : ℕ}
    (hp : homogeneous p d) : homogeneous (scale c p) d := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact hp b hb

private theorem homogeneous_multiply {p q : Terms} {d f : ℕ}
    (hp : homogeneous p d) (hq : homogeneous q f) : homogeneous (multiply p q) (d + f) := by
  intro a ha
  change a ∈ (p.map (fun b => q.map (mulTerm b))).flatten at ha
  obtain ⟨row, hrow, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  have h₁ := hp b hb
  have h₂ := hq c hc
  simp only [exponentDegree, mulTerm, addExponents] at *
  omega

private theorem homogeneous_terms (f : Exponents → ℤ) : homogeneous (terms f) 5 := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have h : (SpectrumData.spectra.all fun s => exponentDegree s == 5) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)

private def packingBase : ℤ := 2 ^ 64

private def encoded (p : Terms) : ℤ :=
  p.foldl (fun acc (s, c) => acc + c * ((1 <<< (64 * exponentKey s) : ℕ) : ℤ)) 0

private theorem eval_packedPoly (p : Terms) : (packedPoly p).eval packingBase = encoded p := by
  have aux (c : ℤ) (p : Terms) :
      p.foldl (fun acc (s, a) => acc + a * ((1 <<< (64 * exponentKey s) : ℕ) : ℤ)) c =
      c + (packedPoly p).eval packingBase := by
    induction p generalizing c with
    | nil => simp [packedPoly]
    | cons a p ih =>
      rw [List.foldl_cons, ih]
      simp only [packedPoly, Polynomial.eval_add, Polynomial.eval_monomial,
        Nat.one_shiftLeft, Nat.cast_pow, Nat.cast_ofNat, packingBase, pow_mul, add_assoc]
  simpa only [encoded, zero_add] using (aux 0 p).symm

/- Each expression records its total degree. Packing uses only the first three
   exponents because the fourth is determined by the total degree. -/
private inductive Expression : ℕ → Type
  | leaf (f : Exponents → ℤ) : Expression 5
  | add {d : ℕ} (p q : Expression d) : Expression d
  | mul {d e : ℕ} (p : Expression d) (q : Expression e) : Expression (d + e)
  | scale {d : ℕ} (c : ℤ) (p : Expression d) : Expression d

private def Expression.fold {A : Type} (atom : Terms → A) (add mul : A → A → A)
    (smul : ℤ → A → A) {d : ℕ} : Expression d → A
  | .leaf f => atom (terms f)
  | .add p q => add (fold atom add mul smul p) (fold atom add mul smul q)
  | .mul p q => mul (fold atom add mul smul p) (fold atom add mul smul q)
  | .scale c p => smul c (fold atom add mul smul p)

private def Expression.expand {d : ℕ} (p : Expression d) : Terms :=
  p.fold id List.append multiply QEDE060.scale

private def Expression.encode {d : ℕ} (p : Expression d) : ℤ :=
  p.fold encoded (· + ·) (· * ·) (· * ·)

private def Expression.mass {d : ℕ} (p : Expression d) : ℕ :=
  p.fold QEDE060.mass (· + ·) (· * ·) (fun c m => c.natAbs * m)

private noncomputable def Expression.eval {d : ℕ} (p : Expression d) (x : Fin 4 → ℝ) : ℝ :=
  p.fold (value x) (· + ·) (· * ·) (fun c r => (c : ℝ) * r)

private theorem Expression.homogeneous_expand {d : ℕ} (p : Expression d) : homogeneous p.expand d := by
  induction p with
  | leaf f => exact homogeneous_terms f
  | add _ _ hp hq => exact homogeneous_append hp hq
  | mul _ _ hp hq => exact homogeneous_multiply hp hq
  | scale c _ hp => exact homogeneous_scale c hp

private theorem Expression.eval_expand {d : ℕ} (p : Expression d) (x : Fin 4 → ℝ) :
    value x p.expand = p.eval x := by
  induction p with
  | leaf _ => rfl
  | add p q hp hq =>
    change value x (p.expand ++ q.expand) = p.eval x + q.eval x
    rw [value_append, hp, hq]
  | mul _ _ hp hq => simp only [expand, eval, fold, value_multiply] at *; rw [hp, hq]
  | scale _ _ hp => simp only [expand, eval, fold, value_scale] at *; rw [hp]

private theorem Expression.mass_expand {d : ℕ} (p : Expression d) : QEDE060.mass p.expand = p.mass := by
  induction p with
  | leaf _ => rfl
  | add p q hp hq =>
    change QEDE060.mass (p.expand ++ q.expand) = p.mass + q.mass
    rw [mass_append, hp, hq]
  | mul _ _ hp hq => simp only [expand, Expression.mass, fold, mass_multiply] at *; rw [hp, hq]
  | scale _ _ hp => simp only [expand, Expression.mass, fold, mass_scale] at *; rw [hp]

private theorem Expression.encode_expand {d : ℕ} (p : Expression d) :
    (packedPoly p.expand).eval packingBase = p.encode := by
  induction p with
  | leaf _ => exact eval_packedPoly _
  | add p q hp hq =>
    change (packedPoly (p.expand ++ q.expand)).eval packingBase = p.encode + q.encode
    rw [packedPoly_append, Polynomial.eval_add, hp, hq]
  | mul _ _ hp hq =>
    simp only [expand, encode, fold, packedPoly_multiply, Polynomial.eval_mul] at *; rw [hp, hq]
  | scale _ _ hp =>
    simp only [expand, encode, fold, packedPoly_scale, Polynomial.eval_mul, Polynomial.eval_C] at *; rw [hp]

private def checkExpression {d : ℕ} (p : Expression d) (q : Terms) : Bool :=
  (certifiedPositive q && (q.all fun a => exponentDegree a.1 == d)) &&
    (decide (p.mass + mass q < packingBase.natAbs) && (p.encode == encoded q))

private theorem eval_pos_of_check {d : ℕ} (p : Expression d) (q : Terms)
    (hd : d < 21) (checks : checkExpression p q = true) (x : Fin 4 → ℝ)
    (hx : ∀ i, 0 < x i) : 0 < p.eval x := by
  simp only [checkExpression, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at checks
  have eqPacked : packedPoly p.expand = packedPoly q := by
    apply packedPoly_eq _ _ packingBase (by decide)
    · rw [p.mass_expand]
      exact checks.2.1
    · rw [p.encode_expand, eval_packedPoly]
      exact checks.2.2
  rw [← p.eval_expand, value_eq_unpackValue x d p.expand hd p.homogeneous_expand,
    eqPacked, ← value_eq_unpackValue x d q hd checks.1.2]
  exact value_pos x hx q checks.1.1

private def pExpr : Expression 5 := .leaf (fun _ => 1)
private def vExpr (i : Fin 4) : Expression 5 := .leaf (coord i)
private def mExpr (i j : Fin 4) : Expression 5 :=
  .leaf (fun s => (if i = j then 2 else 0) * coord i s - coord i s * coord j s)

local infixl:65 " +ₚ " => Expression.add
local infixl:70 " *ₚ " => Expression.mul
local notation:73 c:74 " •ₚ " p:74 => Expression.scale c p

private def cofactor (a b c d : Fin 4) : Expression 10 :=
  mExpr a c *ₚ mExpr b d +ₚ (-1) •ₚ (mExpr a d *ₚ mExpr b c)

private def leadingOne : Expression 10 :=
  5 •ₚ (pExpr *ₚ mExpr 0 0) +ₚ 3 •ₚ (vExpr 0 *ₚ vExpr 0)

/- Writing the covariance matrix as 5 P M + 3 v vᵀ extracts 5 P and
   (5 P)² from its second and third leading minors. This keeps the largest
   coefficient certificate in degree twenty. -/
private def leadingTwo : Expression 15 :=
  let det := cofactor 0 1 0 1
  let diag₀ := (vExpr 0 *ₚ vExpr 0) *ₚ mExpr 1 1
  let diag₁ := (vExpr 1 *ₚ vExpr 1) *ₚ mExpr 0 0
  let off := (vExpr 0 *ₚ vExpr 1) *ₚ mExpr 0 1
  5 •ₚ (pExpr *ₚ det) +ₚ 3 •ₚ (diag₀ +ₚ diag₁ +ₚ (-2) •ₚ off)

private def leadingThree : Expression 20 :=
  let c₀₀ := cofactor 1 2 1 2
  let c₀₁ := (-1) •ₚ cofactor 1 2 0 2
  let c₀₂ := cofactor 1 2 0 1
  let c₁₁ := cofactor 0 2 0 2
  let c₁₂ := (-1) •ₚ cofactor 0 2 0 1
  let c₂₂ := cofactor 0 1 0 1
  let det := mExpr 0 0 *ₚ c₀₀ +ₚ mExpr 0 1 *ₚ c₀₁ +ₚ mExpr 0 2 *ₚ c₀₂
  let diag := (vExpr 0 *ₚ vExpr 0) *ₚ c₀₀ +ₚ (vExpr 1 *ₚ vExpr 1) *ₚ c₁₁ +ₚ
    (vExpr 2 *ₚ vExpr 2) *ₚ c₂₂
  let off := (vExpr 0 *ₚ vExpr 1) *ₚ c₀₁ +ₚ (vExpr 0 *ₚ vExpr 2) *ₚ c₀₂ +ₚ
    (vExpr 1 *ₚ vExpr 2) *ₚ c₁₂
  5 •ₚ (pExpr *ₚ det) +ₚ 3 •ₚ (diag +ₚ 2 •ₚ off)

/-- The coefficient and packed integer checks for the three leading minors. -/
def covarianceCertificateChecks : Bool :=
  (checkExpression leadingOne ConcavityCoefficientData.minor1 &&
    checkExpression leadingTwo ConcavityCoefficientData.minor2) &&
    checkExpression leadingThree ConcavityCoefficientData.minor3

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem leadingOne_checks : checkExpression leadingOne ConcavityCoefficientData.minor1 = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem leadingTwo_checks : checkExpression leadingTwo ConcavityCoefficientData.minor2 = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem leadingThree_checks : checkExpression leadingThree ConcavityCoefficientData.minor3 = true := by
  decide +kernel

/-- Lean's kernel verifies all three packed integer certificates. -/
theorem covarianceCertificateChecks_true : covarianceCertificateChecks = true := by
  simp only [covarianceCertificateChecks, leadingOne_checks, leadingTwo_checks,
    leadingThree_checks, Bool.and_self]

private theorem value_terms_combination (x : Fin 4 → ℝ) (c : ℤ) (f g : Exponents → ℤ) :
    value x (terms fun s => c * f s - g s) = (c : ℝ) * value x (terms f) - value x (terms g) := by
  unfold terms
  generalize SpectrumData.spectra = l
  induction l with
  | nil => simp [value]
  | cons s l ih =>
    simp only [List.map_cons, value_cons, termValue, Int.cast_mul, Int.cast_sub, ih]
    ring

private noncomputable def momentMatrix (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  (if i = j then 2 else 0) * firstMoment x i - secondMoment x i j

private theorem mExpr_eval (x : Fin 4 → ℝ) (i j : Fin 4) : (mExpr i j).eval x = momentMatrix x i j := by
  simp only [mExpr, Expression.eval, Expression.fold, value_terms_combination, momentMatrix,
    firstMoment, secondMoment]
  split <;> simp

private theorem momentMatrix_symm (x : Fin 4 → ℝ) (i j : Fin 4) :
    momentMatrix x i j = momentMatrix x j i := by
  have h : secondMoment x i j = secondMoment x j i := by
    simp only [secondMoment, mul_comm (coord i _) (coord j _)]
  by_cases e : i = j
  · subst j
    rfl
  · simp [momentMatrix, e, Ne.symm e, h]

private theorem covEntry_factor (x : Fin 4 → ℝ) (i j : Fin 4) :
    covarianceEntry x i j = 5 * partition x * momentMatrix x i j +
      3 * firstMoment x i * firstMoment x j := by
  unfold covarianceEntry momentMatrix
  split <;> ring

theorem covarianceEntry_symm (x : Fin 4 → ℝ) (i j : Fin 4) :
    covarianceEntry x i j = covarianceEntry x j i := by
  rw [covEntry_factor, covEntry_factor, momentMatrix_symm x i j]
  ring

private theorem vExpr_eval (x : Fin 4 → ℝ) (i : Fin 4) : (vExpr i).eval x = firstMoment x i := rfl
private theorem pExpr_eval (x : Fin 4 → ℝ) : pExpr.eval x = partition x := rfl

private theorem eval_addExpr (x : Fin 4 → ℝ) {d : ℕ} (p q : Expression d) :
    (p +ₚ q).eval x = p.eval x + q.eval x := rfl
private theorem eval_mulExpr (x : Fin 4 → ℝ) {d e : ℕ} (p : Expression d) (q : Expression e) :
    (p *ₚ q).eval x = p.eval x * q.eval x := rfl
private theorem eval_scaleExpr (x : Fin 4 → ℝ) {d : ℕ} (a : ℤ) (p : Expression d) :
    (a •ₚ p).eval x = (a : ℝ) * p.eval x := rfl

private theorem partition_pos (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) : 0 < partition x :=
  value_pos x hx (terms (fun _ => 1)) (by decide +kernel)

private theorem covariance_first_eq (x : Fin 4 → ℝ) : covarianceEntry x 0 0 = leadingOne.eval x := by
  simp only [covEntry_factor, leadingOne, eval_addExpr, eval_mulExpr, eval_scaleExpr,
    pExpr_eval, mExpr_eval, vExpr_eval, Int.cast_ofNat]
  ring

private theorem covariance_second_eq (x : Fin 4 → ℝ) :
    covarianceEntry x 0 0 * covarianceEntry x 1 1 - covarianceEntry x 0 1 * covarianceEntry x 1 0 =
      (5 * partition x) * leadingTwo.eval x := by
  simp only [covEntry_factor, leadingTwo, cofactor, eval_addExpr, eval_mulExpr, eval_scaleExpr,
    pExpr_eval, mExpr_eval, vExpr_eval, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    momentMatrix_symm x 1 0]
  ring

private theorem covariance_third_eq (x : Fin 4 → ℝ) :
    covarianceEntry x 0 0 *
        (covarianceEntry x 1 1 * covarianceEntry x 2 2 -
          covarianceEntry x 1 2 * covarianceEntry x 2 1) -
      covarianceEntry x 0 1 *
        (covarianceEntry x 1 0 * covarianceEntry x 2 2 -
          covarianceEntry x 1 2 * covarianceEntry x 2 0) +
      covarianceEntry x 0 2 *
        (covarianceEntry x 1 0 * covarianceEntry x 2 1 -
          covarianceEntry x 1 1 * covarianceEntry x 2 0) =
    (5 * partition x) ^ 2 * leadingThree.eval x := by
  simp only [covEntry_factor, leadingThree, cofactor, eval_addExpr, eval_mulExpr, eval_scaleExpr,
    pExpr_eval, mExpr_eval, vExpr_eval, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    momentMatrix_symm x 1 0, momentMatrix_symm x 2 0, momentMatrix_symm x 2 1]
  ring

theorem covariance_first_minor_pos (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < covarianceEntry x 0 0 := by
  rw [covariance_first_eq]
  exact eval_pos_of_check _ _ (by decide) leadingOne_checks x hx

private theorem covariance_second_minor_pos (checks : covarianceCertificateChecks = true)
    (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < covarianceEntry x 0 0 * covarianceEntry x 1 1 -
      covarianceEntry x 0 1 * covarianceEntry x 1 0 := by
  simp only [covarianceCertificateChecks, Bool.and_eq_true_iff] at checks
  rw [covariance_second_eq]
  exact mul_pos (mul_pos (by norm_num) (partition_pos x hx))
    (eval_pos_of_check _ _ (by decide) checks.1.2 x hx)

private theorem covariance_third_minor_pos (checks : covarianceCertificateChecks = true)
    (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) :
    0 < covarianceEntry x 0 0 *
        (covarianceEntry x 1 1 * covarianceEntry x 2 2 -
          covarianceEntry x 1 2 * covarianceEntry x 2 1) -
      covarianceEntry x 0 1 *
        (covarianceEntry x 1 0 * covarianceEntry x 2 2 -
          covarianceEntry x 1 2 * covarianceEntry x 2 0) +
      covarianceEntry x 0 2 *
        (covarianceEntry x 1 0 * covarianceEntry x 2 1 -
          covarianceEntry x 1 1 * covarianceEntry x 2 0) := by
  simp only [covarianceCertificateChecks, Bool.and_eq_true_iff] at checks
  rw [covariance_third_eq]
  exact mul_pos (pow_pos (mul_pos (by norm_num) (partition_pos x hx)) 2)
    (eval_pos_of_check _ _ (by decide) checks.2 x hx)

/-- The covariance comparison on the three independent coordinates from a certificate. -/
theorem covariance_quadratic_pos_of_certificate (checks : covarianceCertificateChecks = true)
    (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) (r s t : ℝ)
    (hne : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) :
    0 < covarianceEntry x 0 0 * r ^ 2 + 2 * covarianceEntry x 0 1 * r * s +
      2 * covarianceEntry x 0 2 * r * t + covarianceEntry x 1 1 * s ^ 2 +
      2 * covarianceEntry x 1 2 * s * t + covarianceEntry x 2 2 * t ^ 2 := by
  apply quadratic_pos_of_leading_minors _ _ _ _ _ _ (covariance_first_minor_pos x hx)
    _ _ r s t hne
  · simpa only [covarianceEntry_symm x 1 0, ← pow_two] using
      covariance_second_minor_pos checks x hx
  · simpa only [covarianceEntry_symm x 1 0, covarianceEntry_symm x 2 0,
      covarianceEntry_symm x 2 1, ← pow_two] using covariance_third_minor_pos checks x hx

/-- Strict positivity on nonzero vectors with fourth coordinate zero. -/
theorem covariance_quadratic_pos (x : Fin 4 → ℝ) (hx : ∀ i, 0 < x i) (r s t : ℝ)
    (hne : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) :
    0 < covarianceEntry x 0 0 * r ^ 2 + 2 * covarianceEntry x 0 1 * r * s +
      2 * covarianceEntry x 0 2 * r * t + covarianceEntry x 1 1 * s ^ 2 +
      2 * covarianceEntry x 1 2 * s * t + covarianceEntry x 2 2 * t ^ 2 :=
  covariance_quadratic_pos_of_certificate covarianceCertificateChecks_true x hx r s t hne

end QEDE060
