module

public import QWE.LP.Soundness
public import QWE.Weight3

/-!
# Gap 7, piece 1: kernel-checkable Farkas certificates for the weight LP

The LP families of arXiv:2601.19848 (App. G–H) are re-expressed as explicit lists of
**integer** rows `∑_j c_j A_j ≤ b` (`stdRows`, `weightRows`; the MacWilliams rows are
scaled by `2^n` so every coefficient is an integer). A certificate is a list of
`(row index, multiplier : ℕ)` pairs; `checkCert` is a `Bool` that the kernel can
evaluate with `decide +kernel` (no `native_decide`).

* `checkCert_sound` — a passing certificate refutes every `A` satisfying all rows
  (the Farkas argument, as in `FarkasCert.infeasible`).
* `stdRows_hold`, `weightRows_hold` — **bridge**: any `A` feasible for `StandardLP`
  / `WeightLP` (flags off) satisfies every row.
* `isEmpty_of_checkStd` — a passing `stdRows` certificate shows no `[[n,k,d]]` code
  exists (`k ≥ 1`, `d ≥ 2`).
* `le_codeWeight_of_checkEntry` — a passing per-entry check shows
  `w⋆ ≤ codeWeight C` for every `[[n,k,d]]` code `C`: each `w < w⋆` is excluded
  either by Theorem 12 (`weight3_of_param`, `w = 3`) or by certificates for all
  admissible `(y, parity)` of `WeightLP n k d w y parity false false` (Theorem 28,
  `weightLP_feasible`). Neither `b_single` nor `b_overlap` is used.
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup

variable {n : ℕ}

/-! ## Fast binomials / Krawtchouk values for kernel evaluation -/

/-- Factorial-formula binomial (linear-time to evaluate in the kernel). -/
def chooseF (a b : ℕ) : ℕ := if b ≤ a then a.factorial / (b.factorial * (a - b).factorial) else 0

theorem chooseF_eq (a b : ℕ) : chooseF a b = a.choose b := by
  unfold chooseF
  split_ifs with h
  · exact (Nat.choose_eq_factorial_div_factorial h).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- `kraw` with `chooseF` and a list sum. -/
def krawF (n j z : ℕ) : ℤ :=
  ((List.range (j + 1)).map fun m =>
    (-1 : ℤ) ^ m * 3 ^ (j - m) * (chooseF (n - z) (j - m) : ℤ) * (chooseF z m : ℤ)).sum

theorem list_sum_range_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ((List.range N).map f).sum = ∑ m ∈ Finset.range N, f m := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem krawF_eq (n j z : ℕ) : krawF n j z = kraw n j z := by
  unfold krawF kraw
  rw [list_sum_range_eq]
  simp only [chooseF_eq]

/-- `growthBound` with `chooseF` and list sums. -/
def growthF (n k w y M : ℕ) : ℕ :=
  ((List.range (n - k - y + 1)).map fun p => ((List.range (y + 1)).map fun q =>
    if p * (w - 1) + q * w ≤ M then chooseF (n - k - y) p * chooseF y q else 0).sum).sum

theorem growthF_eq (n k w y M : ℕ) : growthF n k w y M = growthBound n k w y M := by
  unfold growthF growthBound
  rw [list_sum_range_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [list_sum_range_eq]
  simp only [chooseF_eq]

/-! ## Integer rows -/

/-- An integer row `∑_j coeff j · A j ≤ rhs`. -/
structure Row (n : ℕ) where
  coeff : Fin (n + 1) → ℤ
  rhs : ℤ

/-- Semantics of a row at a rational point. -/
def Row.Holds (r : Row n) (A : Fin (n + 1) → ℚ) : Prop :=
  ∑ j, (r.coeff j : ℚ) * A j ≤ (r.rhs : ℚ)

/-- The trivially true row `0 ≤ 0` (default for out-of-range indices). -/
def trivRow : Row n := ⟨fun _ => 0, 0⟩

theorem trivRow_holds (A : Fin (n + 1) → ℚ) : (trivRow : Row n).Holds A := by
  simp [Row.Holds, trivRow]

/-- Indicator coefficient vector of a predicate on indices. -/
def ind (p : ℕ → Prop) [DecidablePred p] : Fin (n + 1) → ℤ := fun j => if p j then 1 else 0

/-- `e_i`. -/
def unit (i : Fin (n + 1)) : Fin (n + 1) → ℤ := fun j => if j = i then 1 else 0

/-- Rows encoding `StandardLP n (2^k) d` ((115b)–(115e)). Order:
`A₀ ≤ 1`, `-A₀ ≤ -1`, `-A_i ≤ 0`, `2^n A_i - 2^k (MA)_i ≤ 0` (all `i`),
`2^k (MA)_i - 2^n A_i ≤ 0` (`i < d`, else trivial), `-(M̃A)_i ≤ 0`. -/
def stdRows (n k d : ℕ) : List (Row n) :=
  [⟨unit 0, 1⟩, ⟨fun j => -unit 0 j, -1⟩] ++
  (List.finRange (n + 1)).map (fun (i : Fin (n + 1)) => ⟨fun j => -unit i j, 0⟩) ++
  (List.finRange (n + 1)).map (fun (i : Fin (n + 1)) =>
    ⟨fun j => 2 ^ n * unit i j - 2 ^ k * krawF n i j, 0⟩) ++
  (List.finRange (n + 1)).map (fun (i : Fin (n + 1)) =>
    if (i : ℕ) < d then ⟨fun j => 2 ^ k * krawF n i j - 2 ^ n * unit i j, 0⟩ else trivRow) ++
  (List.finRange (n + 1)).map (fun (i : Fin (n + 1)) => ⟨fun j => -((-1) ^ (j : ℕ) * krawF n i j), 0⟩)

/-- Rows encoding `WeightLP n k d w y parity false false` ((133b)–(133f)). After
`stdRows`: `-A_i ≤ -y` at `i = w` (else trivial), `∑_{i<w} A_i ≤ 2^{n-k-y}`, growth
rows for `M ∈ [w-1, n-1]` (else trivial), and the parity equality as two rows. -/
def weightRows (n k d w y parity : ℕ) : List (Row n) :=
  stdRows n k d ++
  (List.finRange (n + 1)).map (fun (i : Fin (n + 1)) =>
    if (i : ℕ) = w then ⟨fun j => -unit i j, -(y : ℤ)⟩ else trivRow) ++
  [⟨ind (· < w), 2 ^ (n - k - y)⟩] ++
  (List.range n).map (fun M =>
    if w - 1 ≤ M then ⟨fun j => -ind (· ≤ M) j, -(growthF n k w y M : ℤ)⟩
    else trivRow) ++
  [⟨ind (fun j => j % 2 = 0), 2 ^ (n - k - parity)⟩,
   ⟨fun j => -ind (fun j => j % 2 = 0) j, -(2 ^ (n - k - parity) : ℤ)⟩]

/-! ## The checker and its soundness -/

/-- Multiplier-weighted coefficient sums of a certificate. -/
def combo (rows : List (Row n)) (cert : List (ℕ × ℕ)) (j : Fin (n + 1)) : ℤ :=
  (cert.map fun p => (p.2 : ℤ) * (rows.getD p.1 trivRow).coeff j).sum

def comboRhs (rows : List (Row n)) (cert : List (ℕ × ℕ)) : ℤ :=
  (cert.map fun p => (p.2 : ℤ) * (rows.getD p.1 trivRow).rhs).sum

/-- Farkas check: `∑ y_r c_r = 0` coordinatewise and `∑ y_r b_r < 0` (`y_r ∈ ℕ`). -/
def checkCert (rows : List (Row n)) (cert : List (ℕ × ℕ)) : Bool :=
  (List.finRange (n + 1)).all (fun j => combo rows cert j == 0) && decide (comboRhs rows cert < 0)

theorem getD_holds {rows : List (Row n)} {A : Fin (n + 1) → ℚ}
    (h : ∀ r ∈ rows, r.Holds A) (i : ℕ) : (rows.getD i trivRow).Holds A := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : rows[i]? with
  | none => exact trivRow_holds A
  | some r => exact h r (List.mem_of_getElem? hi)

theorem combo_eval (rows : List (Row n)) (cert : List (ℕ × ℕ)) (A : Fin (n + 1) → ℚ) :
    (cert.map fun p => (p.2 : ℚ) * ∑ j, ((rows.getD p.1 trivRow).coeff j : ℚ) * A j).sum =
      ∑ j, (combo rows cert j : ℚ) * A j := by
  induction cert with
  | nil => simp [combo]
  | cons p cs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [combo, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **Soundness of the checker.** -/
theorem checkCert_sound {rows : List (Row n)} {cert : List (ℕ × ℕ)} (A : Fin (n + 1) → ℚ)
    (hrows : ∀ r ∈ rows, r.Holds A) (h : checkCert rows cert = true) : False := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨h0, hneg⟩ := h
  have hle : (cert.map fun p => (p.2 : ℚ) * ∑ j, ((rows.getD p.1 trivRow).coeff j : ℚ) * A j).sum ≤
      (cert.map fun p => (p.2 : ℚ) * ((rows.getD p.1 trivRow).rhs : ℚ)).sum := by
    apply List.sum_le_sum
    intro p _
    exact mul_le_mul_of_nonneg_left (getD_holds hrows p.1) (by positivity)
  rw [combo_eval] at hle
  have hz : ∑ j, (combo rows cert j : ℚ) * A j = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [h0 j (List.mem_finRange j)]; simp
  have hr : (cert.map fun p => (p.2 : ℚ) * ((rows.getD p.1 trivRow).rhs : ℚ)).sum =
      (comboRhs rows cert : ℚ) := by
    simp [comboRhs, Int.cast_list_sum, List.map_map, Function.comp_def]
  have : (comboRhs rows cert : ℚ) < 0 := by exact_mod_cast hneg
  linarith

/-! ## Bridge: LP feasibility ⇒ every row holds -/

theorem sum_unit (i : Fin (n + 1)) (A : Fin (n + 1) → ℚ) :
    ∑ j, ((unit i j : ℤ) : ℚ) * A j = A i := by
  simp [unit]

theorem sum_ind (p : ℕ → Prop) [DecidablePred p] (A : Fin (n + 1) → ℚ) :
    ∑ j, ((ind p j : ℤ) : ℚ) * A j = sumWhere A p := by
  simp [ind, sumWhere, Finset.sum_filter]

theorem sum_mac (i : Fin (n + 1)) (A : Fin (n + 1) → ℚ) :
    ∑ j : Fin (n + 1), ((krawF n i j : ℤ) : ℚ) * A j = mulRow (macWilliamsM n) A i := by
  simp [mulRow, macWilliamsM, krawF_eq]

theorem sum_shadow (i : Fin (n + 1)) (A : Fin (n + 1) → ℚ) :
    ∑ j : Fin (n + 1), (((-1) ^ (j : ℕ) * krawF n i j : ℤ) : ℚ) * A j =
      mulRow (shadowM n) A i := by
  simp [mulRow, shadowM, krawF_eq]

theorem sum_neg (c : Fin (n + 1) → ℤ) (A : Fin (n + 1) → ℚ) :
    ∑ j, ((-c j : ℤ) : ℚ) * A j = -∑ j, (c j : ℚ) * A j := by
  simp [neg_mul, Finset.sum_neg_distrib]

theorem sum_lin (a b : ℤ) (c e : Fin (n + 1) → ℤ) (A : Fin (n + 1) → ℚ) :
    ∑ j, ((a * c j - b * e j : ℤ) : ℚ) * A j =
      (a : ℚ) * ∑ j, (c j : ℚ) * A j - (b : ℚ) * ∑ j, (e j : ℚ) * A j := by
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- **Bridge (standard rows).** -/
theorem stdRows_hold {k d : ℕ} {A : Fin (n + 1) → ℚ} (hA : StandardLP n (2 ^ k) d A) :
    ∀ r ∈ stdRows n k d, r.Holds A := by
  have h2n : (0 : ℚ) < 2 ^ n := by positivity
  have key : ∀ i : Fin (n + 1), A i ≤ ((2 ^ k : ℕ) : ℚ) / 2 ^ n * mulRow (macWilliamsM n) A i →
      (2 : ℚ) ^ n * A i - 2 ^ k * mulRow (macWilliamsM n) A i ≤ 0 := by
    intro i h
    rw [div_mul_eq_mul_div, le_div_iff₀ h2n] at h
    push_cast at h
    linarith
  intro r hr
  simp only [stdRows, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange, true_and,
    List.not_mem_nil, or_false] at hr
  rcases hr with (((((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · simp [Row.Holds, sum_unit, hA.a0]
  · simp only [Row.Holds]; rw [sum_neg, sum_unit, hA.a0]; norm_num
  · simp only [Row.Holds]; rw [sum_neg, sum_unit]; simpa using hA.nonneg i
  · simp only [Row.Holds]
    rw [sum_lin, sum_unit, sum_mac]
    push_cast
    by_cases hi : (i : ℕ) < d
    · exact key i (le_of_eq (hA.macW_eq i hi).symm)
    · exact key i (hA.macW_ge i (by omega))
  · split_ifs with hi
    · simp only [Row.Holds]
      rw [sum_lin, sum_unit, sum_mac]
      have := hA.macW_eq i hi
      rw [div_mul_eq_mul_div, div_eq_iff h2n.ne'] at this
      push_cast at this ⊢
      linarith
    · exact trivRow_holds A
  · simp only [Row.Holds]; rw [sum_neg, sum_shadow]; simpa using hA.shadow i

/-- **Bridge (weight rows, flags off).** -/
theorem weightRows_hold {k d w y parity : ℕ} {A : Fin (n + 1) → ℚ}
    (hA : WeightLP n k d w y parity false false A) :
    ∀ r ∈ weightRows n k d w y parity, r.Holds A := by
  intro r hr
  simp only [weightRows, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange,
    List.mem_range, true_and, List.not_mem_nil, or_false] at hr
  rcases hr with ((((h | ⟨i, rfl⟩) | rfl) | ⟨M, hM, rfl⟩) | rfl | rfl)
  · exact stdRows_hold hA.std r h
  · split_ifs with hi
    · simp only [Row.Holds]; rw [sum_neg, sum_unit]; have := hA.aw i hi; push_cast; linarith
    · exact trivRow_holds A
  · simp only [Row.Holds]; rw [sum_ind]; exact_mod_cast hA.low
  · split_ifs with hM'
    · simp only [Row.Holds]; rw [sum_neg, sum_ind, growthF_eq]
      have := hA.growth M hM' (by omega)
      push_cast; linarith
    · exact trivRow_holds A
  · simp only [Row.Holds]; rw [sum_ind, hA.parityEq]; push_cast; exact le_refl _
  · simp only [Row.Holds]; rw [sum_neg, sum_ind, hA.parityEq]; push_cast; exact le_refl _

/-! ## Per-entry checks and their consequences for codes -/

/-- No `[[n,k,d]]` code (`k ≥ 1`, `d ≥ 2`) if the standard LP (115) has a passing
certificate. -/
theorem isEmpty_of_checkStd {k d : ℕ} {cert : List (ℕ × ℕ)} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (h : checkCert (stdRows n k d) cert = true) : IsEmpty (StabilizerCodeWithDistance n k d) :=
  ⟨fun C => by
    obtain ⟨y, p, -, hW⟩ := weightLP_feasible C (codeWeight C.toStabilizerGroup) hk hd rfl
    exact checkCert_sound _ (stdRows_hold hW.std) h⟩

/-- Boolean form of `Admissible` (eqs. (130)–(131), (134)). -/
def admissibleB (n k w y p : ℕ) : Bool :=
  decide (max 1 (2 * n - (w - 1) * (n - k)) ≤ y) && decide (y ≤ n - k) && decide (p ≤ 1) &&
    decide (w % 2 = 1 → p = 1) && decide (w % 2 = 0 → y = n - k → p = 0)

theorem admissibleB_of {n k w y p : ℕ} (h : Admissible n k w y p) : admissibleB n k w y p = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [admissibleB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

/-- Certificates for weight `w`: every admissible `(y, parity)` has a passing one. -/
def checkW (n k d w : ℕ) (certs : List ((ℕ × ℕ) × List (ℕ × ℕ))) : Bool :=
  (List.range (n - k + 1)).all fun y => (List.range 2).all fun p =>
    !admissibleB n k w y p || checkCert (weightRows n k d w y p) ((certs.lookup (y, p)).getD [])

/-- Check of a lower bound `w⋆`: every `w < w⋆` is excluded by Theorem 12 (`w = 3`)
or by `checkW`. -/
def checkEntry (n k d wstar : ℕ) (certs : List (ℕ × List ((ℕ × ℕ) × List (ℕ × ℕ)))) : Bool :=
  (List.range wstar).all fun w =>
    (decide (w = 3) && (decide (d ≠ 2) || decide (n < 4 * k))) ||
      checkW n k d w ((certs.lookup w).getD [])

/-- **A passing entry check is a lower bound on the code weight.** -/
theorem le_codeWeight_of_checkEntry {k d wstar : ℕ}
    {certs : List (ℕ × List ((ℕ × ℕ) × List (ℕ × ℕ)))} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (h : checkEntry n k d wstar certs = true) (C : StabilizerCodeWithDistance n k d) :
    wstar ≤ codeWeight C.toStabilizerGroup := by
  by_contra hlt
  push Not at hlt
  have hw := List.all_eq_true.mp h _ (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with ⟨h3, h4⟩ | hW
  · obtain ⟨hd2, h4k⟩ := weight3_of_param C _ hk hd rfl (by omega)
    omega
  · obtain ⟨y, p, hadm, hLP⟩ := weightLP_feasible C _ hk hd rfl
    have hy := List.all_eq_true.mp hW y (List.mem_range.mpr (by have := hadm.y_hi; omega))
    have hp := List.all_eq_true.mp hy p (List.mem_range.mpr (by have := hadm.parity_le; omega))
    rw [admissibleB_of hadm] at hp
    simp only [Bool.not_true, Bool.false_or] at hp
    exact checkCert_sound _ (weightRows_hold hLP) hp

end QWE.Cert
