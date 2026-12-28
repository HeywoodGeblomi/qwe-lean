-- Side-by-side geometric score bound.
-- Source: https://github.com/unitaryfoundation/qldpc-challenge/issues/17862#issuecomment-8129547994
-- g = 4 k d^2 / (n rho^2 r^4).

namespace SideBySideGeomBound

namespace N

structure Code where
  n : Nat
  k : Nat
  d : Nat
  rho : Nat
  r : Nat
  deriving DecidableEq, Repr

def geo (c : Code) : Nat := c.rho ^ 2 * c.r ^ 4
def num (c : Code) : Nat := 4 * c.k * c.d ^ 2
def den (c : Code) : Nat := c.n * geo c

/-- Cross-multiplied form of g(a) ≤ g(b). -/
def CrossLE (a b : Code) : Prop := num a * den b ≤ num b * den a
/-- Cross-multiplied form of g(a) < g(b). -/
def CrossLT (a b : Code) : Prop := num a * den b < num b * den a

def Valid (c : Code) : Prop := 0 < c.n ∧ 0 < c.rho ∧ 0 < c.r

def merge (a b : Code) : Code :=
  ⟨a.n + b.n, a.k + b.k, min a.d b.d, max a.rho b.rho, max a.r b.r⟩

/-- Combine a nonempty collection, given by its head and tail. -/
def combine (a : Code) : List Code → Code
  | [] => a
  | b :: bs => merge a (combine b bs)

/-- The combined parameters are no better than those of this component. -/
def Dominates (c x : Code) : Prop := c.d ≤ x.d ∧ x.rho ≤ c.rho ∧ x.r ≤ c.r

theorem geo_pos {c : Code} (h : Valid c) : 0 < geo c :=
  Nat.mul_pos (Nat.pow_pos h.2.1) (Nat.pow_pos h.2.2)

theorem den_pos {c : Code} (h : Valid c) : 0 < den c :=
  Nat.mul_pos h.1 (geo_pos h)

theorem merge_valid {a b : Code} (ha : Valid a) : Valid (merge a b) :=
  ⟨Nat.add_pos_left ha.1 _,
   Nat.lt_of_lt_of_le ha.2.1 (Nat.le_max_left _ _),
   Nat.lt_of_lt_of_le ha.2.2 (Nat.le_max_left _ _)⟩

theorem combine_valid (a : Code) (rest : List Code)
    (h : ∀ x, x ∈ a :: rest → Valid x) : Valid (combine a rest) := by
  induction rest generalizing a with
  | nil => exact h a (List.Mem.head _)
  | cons b bs ih =>
    exact merge_valid (h a (List.Mem.head _))

theorem combine_dominates (a : Code) (rest : List Code) :
    ∀ x, x ∈ a :: rest → Dominates (combine a rest) x := by
  induction rest generalizing a with
  | nil =>
    intro x hx
    cases hx with
    | head => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | tail _ h => cases h
  | cons b bs ih =>
    intro x hx
    cases hx with
    | head => exact ⟨Nat.min_le_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
    | tail _ hx =>
      have ht := ih b x hx
      exact ⟨Nat.le_trans (Nat.min_le_right _ _) ht.1,
        Nat.le_trans ht.2.1 (Nat.le_max_right _ _),
        Nat.le_trans ht.2.2 (Nat.le_max_right _ _)⟩

/-- Component inequality for an arbitrary upper bound P/Q. -/
theorem component (c x : Code) (P Q : Nat) (hx : 0 < geo x)
    (hd : Dominates c x) (hb : num x * Q ≤ P * den x) :
    (4 * x.k * c.d ^ 2) * Q ≤ (P * x.n) * geo c := by
  apply Nat.le_of_mul_le_mul_right (c := geo x) ?_ hx
  have h1 : (4 * x.k * c.d ^ 2) * Q * geo x ≤ num x * Q * geo x :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd.1 2)))
  have h2 : num x * Q * geo x ≤ P * den x * geo x :=
    Nat.mul_le_mul_right _ hb
  have hg : geo x ≤ geo c :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hd.2.1 2) (Nat.pow_le_pow_left hd.2.2 4)
  have h3 : P * den x * geo x ≤ (P * x.n) * geo c * geo x := by
    unfold den
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

theorem expand_left (a b : Code) (d Q : Nat) :
    (4 * (a.k + b.k) * d ^ 2) * Q =
      (4 * a.k * d ^ 2) * Q + (4 * b.k * d ^ 2) * Q := by
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]

theorem expand_right (a b : Code) (P G : Nat) :
    (P * (a.n + b.n)) * G = (P * a.n) * G + (P * b.n) * G := by
  rw [Nat.mul_add, Nat.add_mul]

/-- General cross-multiplied bound against any upper bound P/Q. -/
theorem combine_upper (a : Code) (rest : List Code) (P Q : Nat)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hb : ∀ x, x ∈ a :: rest → num x * Q ≤ P * den x) :
    num (combine a rest) * Q ≤ P * den (combine a rest) := by
  have key : ∀ (a : Code) (rest : List Code) (c : Code),
      (∀ x, x ∈ a :: rest → Valid x) →
      (∀ x, x ∈ a :: rest → num x * Q ≤ P * den x) →
      (∀ x, x ∈ a :: rest → Dominates c x) →
      (4 * (combine a rest).k * c.d ^ 2) * Q ≤
        (P * (combine a rest).n) * geo c := by
    intro a rest
    induction rest generalizing a with
    | nil =>
      intro c hv hb hd
      exact component c a P Q (geo_pos (hv a (List.Mem.head _)))
        (hd a (List.Mem.head _)) (hb a (List.Mem.head _))
    | cons b bs ih =>
      intro c hv hb hd
      have h1 := component c a P Q (geo_pos (hv a (List.Mem.head _)))
        (hd a (List.Mem.head _)) (hb a (List.Mem.head _))
      have h2 := ih b c (fun x hx => hv x (List.Mem.tail _ hx))
        (fun x hx => hb x (List.Mem.tail _ hx))
        (fun x hx => hd x (List.Mem.tail _ hx))
      change (4 * (a.k + (combine b bs).k) * c.d ^ 2) * Q ≤
        (P * (a.n + (combine b bs).n)) * geo c
      rw [expand_left, expand_right]
      exact Nat.add_le_add h1 h2
  have h := key a rest (combine a rest) hv hb (combine_dominates a rest)
  unfold den
  rw [← Nat.mul_assoc]
  exact h

theorem cross_refl (a : Code) : CrossLE a a := Nat.le_refl _

theorem cross_trans {a b c : Code} (hb : Valid b)
    (h1 : CrossLE a b) (h2 : CrossLE b c) : CrossLE a c := by
  apply Nat.le_of_mul_le_mul_right (c := den b) ?_ (den_pos hb)
  have l : (num a * den c) * den b = (num a * den b) * den c := by ac_rfl
  have m : (num b * den a) * den c = (num b * den c) * den a := by ac_rfl
  have r : (num c * den b) * den a = (num c * den a) * den b := by ac_rfl
  rw [l, ← r]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h1)
    (m ▸ Nat.mul_le_mul_right _ h2)

theorem exists_max (a : Code) (rest : List Code)
    (hv : ∀ x, x ∈ a :: rest → Valid x) :
    ∃ m, m ∈ a :: rest ∧ ∀ x, x ∈ a :: rest → CrossLE x m := by
  induction rest generalizing a with
  | nil =>
    refine ⟨a, List.Mem.head _, ?_⟩
    intro x hx
    cases hx with
    | head => exact cross_refl _
    | tail _ h => cases h
  | cons b bs ih =>
    obtain ⟨m, hm, hmax⟩ := ih b (fun x hx => hv x (List.Mem.tail _ hx))
    have ha := hv a (List.Mem.head _)
    have hmv := hv m (List.Mem.tail _ hm)
    cases Nat.lt_or_ge (num m * den a) (num a * den m) with
    | inl h =>
      have hma : CrossLE m a := Nat.le_of_lt h
      refine ⟨a, List.Mem.head _, ?_⟩
      intro x hx
      cases hx with
      | head => exact cross_refl _
      | tail _ hx => exact cross_trans hmv (hmax x hx) hma
    | inr h =>
      refine ⟨m, List.Mem.tail _ hm, ?_⟩
      intro x hx
      cases hx with
      | head => exact h
      | tail _ hx => exact hmax x hx

/-- Finite nonempty collection: the combined score is at most the score of
some component, and that component has the highest individual score. -/
theorem list_cross (a : Code) (rest : List Code)
    (hv : ∀ x, x ∈ a :: rest → Valid x) :
    ∃ m, m ∈ a :: rest ∧ (∀ x, x ∈ a :: rest → CrossLE x m) ∧
      CrossLE (combine a rest) m := by
  obtain ⟨m, hm, hmax⟩ := exists_max a rest hv
  exact ⟨m, hm, hmax, combine_upper a rest (num m) (den m) hv hmax⟩

theorem two_cross (a b : Code) (ha : Valid a) (hb : Valid b) :
    (CrossLE a b → CrossLE (merge a b) b) ∧
    (CrossLE b a → CrossLE (merge a b) a) := by
  have hv : ∀ x, x ∈ [a, b] → Valid x := by
    intro x hx
    cases hx with
    | head => exact ha
    | tail _ hx =>
      cases hx with
      | head => exact hb
      | tail _ hx => cases hx
  constructor
  · intro h
    apply combine_upper a [b] (num b) (den b) hv
    intro x hx
    cases hx with
    | head => exact h
    | tail _ hx =>
      cases hx with
      | head => exact cross_refl _
      | tail _ hx => cases hx
  · intro h
    apply combine_upper a [b] (num a) (den a) hv
    intro x hx
    cases hx with
    | head => exact cross_refl _
    | tail _ hx =>
      cases hx with
      | head => exact h
      | tail _ hx => cases hx


theorem strict_cancel {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right c hge)))

/-- A component whose own score is strictly below P/Q contributes strictly less. -/
theorem component_strict (c x : Code) (P Q : Nat) (hx : 0 < geo x)
    (hd : Dominates c x) (hb : num x * Q < P * den x) :
    (4 * x.k * c.d ^ 2) * Q < (P * x.n) * geo c := by
  apply strict_cancel (c := geo x)
  have h1 : (4 * x.k * c.d ^ 2) * Q * geo x ≤ num x * Q * geo x :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd.1 2)))
  have h2 : num x * Q * geo x < P * den x * geo x :=
    Nat.mul_lt_mul_of_pos_right hb hx
  have hg : geo x ≤ geo c :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hd.2.1 2) (Nat.pow_le_pow_left hd.2.2 4)
  have h3 : P * den x * geo x ≤ (P * x.n) * geo c * geo x := by
    unfold den
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 h2) h3

/-- Summed contribution of a collection evaluated with fixed combined parameters. -/
theorem weighted_upper (a : Code) (rest : List Code) (c : Code) (P Q : Nat)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hb : ∀ x, x ∈ a :: rest → num x * Q ≤ P * den x)
    (hd : ∀ x, x ∈ a :: rest → Dominates c x) :
    (4 * (combine a rest).k * c.d ^ 2) * Q ≤
      (P * (combine a rest).n) * geo c := by
  induction rest generalizing a with
  | nil =>
    exact component c a P Q (geo_pos (hv a (List.Mem.head _)))
      (hd a (List.Mem.head _)) (hb a (List.Mem.head _))
  | cons b bs ih =>
    have h1 := component c a P Q (geo_pos (hv a (List.Mem.head _)))
      (hd a (List.Mem.head _)) (hb a (List.Mem.head _))
    have h2 := ih b (fun x hx => hv x (List.Mem.tail _ hx))
      (fun x hx => hb x (List.Mem.tail _ hx))
      (fun x hx => hd x (List.Mem.tail _ hx))
    change (4 * (a.k + (combine b bs).k) * c.d ^ 2) * Q ≤
      (P * (a.n + (combine b bs).n)) * geo c
    rw [expand_left, expand_right]
    exact Nat.add_le_add h1 h2

theorem weighted_strict (a : Code) (rest : List Code) (c : Code) (P Q : Nat)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hb : ∀ x, x ∈ a :: rest → num x * Q ≤ P * den x)
    (hd : ∀ x, x ∈ a :: rest → Dominates c x)
    (hs : ∃ x, x ∈ a :: rest ∧
      (4 * x.k * c.d ^ 2) * Q < (P * x.n) * geo c) :
    (4 * (combine a rest).k * c.d ^ 2) * Q <
      (P * (combine a rest).n) * geo c := by
  induction rest generalizing a with
  | nil =>
    obtain ⟨x, hx, hs⟩ := hs
    cases hx with
    | head => exact hs
    | tail _ h => cases h
  | cons b bs ih =>
    have hv' : ∀ x, x ∈ b :: bs → Valid x := fun x hx => hv x (List.Mem.tail _ hx)
    have hb' : ∀ x, x ∈ b :: bs → num x * Q ≤ P * den x :=
      fun x hx => hb x (List.Mem.tail _ hx)
    have hd' : ∀ x, x ∈ b :: bs → Dominates c x :=
      fun x hx => hd x (List.Mem.tail _ hx)
    change (4 * (a.k + (combine b bs).k) * c.d ^ 2) * Q <
      (P * (a.n + (combine b bs).n)) * geo c
    rw [expand_left, expand_right]
    obtain ⟨x, hx, hs⟩ := hs
    cases hx with
    | head =>
      exact Nat.add_lt_add_of_lt_of_le hs (weighted_upper b bs c P Q hv' hb' hd')
    | tail _ hx =>
      exact Nat.add_lt_add_of_le_of_lt
        (component c a P Q (geo_pos (hv a (List.Mem.head _)))
          (hd a (List.Mem.head _)) (hb a (List.Mem.head _)))
        (ih b hv' hb' hd' ⟨x, hx, hs⟩)

theorem combine_strict_of_component (a : Code) (rest : List Code) (P Q : Nat)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hb : ∀ x, x ∈ a :: rest → num x * Q ≤ P * den x)
    (hs : ∃ x, x ∈ a :: rest ∧
      (4 * x.k * (combine a rest).d ^ 2) * Q <
        (P * x.n) * geo (combine a rest)) :
    num (combine a rest) * Q < P * den (combine a rest) := by
  have h := weighted_strict a rest (combine a rest) P Q hv hb
    (combine_dominates a rest) hs
  unfold den
  rw [← Nat.mul_assoc]
  exact h

/-- If any component is strictly below the common upper bound, so is the combination. -/
theorem combine_strict (a : Code) (rest : List Code) (P Q : Nat)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hb : ∀ x, x ∈ a :: rest → num x * Q ≤ P * den x)
    (hs : ∃ x, x ∈ a :: rest ∧ num x * Q < P * den x) :
    num (combine a rest) * Q < P * den (combine a rest) := by
  obtain ⟨x, hx, hs⟩ := hs
  exact combine_strict_of_component a rest P Q hv hb
    ⟨x, hx, component_strict _ x P Q (geo_pos (hv x hx))
      (combine_dominates a rest x hx) hs⟩

theorem pow_eq_cancel {a b : Nat} (i : Nat) (hi : i ≠ 0) (h : a ^ i = b ^ i) : a = b :=
  (Nat.pow_left_inj hi).mp h

/-- Exact local equality criterion for a positive upper bound. -/
theorem component_eq_iff (c x : Code) (P Q : Nat) (hx : Valid x)
    (hP : 0 < P) (hQ : 0 < Q)
    (hd : Dominates c x) (hb : num x * Q ≤ P * den x) :
    (4 * x.k * c.d ^ 2) * Q = (P * x.n) * geo c ↔
      num x * Q = P * den x ∧ c.d = x.d ∧ x.rho = c.rho ∧ x.r = c.r := by
  constructor
  · intro he
    have hgc : 0 < geo c :=
      Nat.mul_pos
        (Nat.pow_pos (Nat.lt_of_lt_of_le hx.2.1 hd.2.1))
        (Nat.pow_pos (Nat.lt_of_lt_of_le hx.2.2 hd.2.2))
    have hR : 0 < (P * x.n) * geo c :=
      Nat.mul_pos (Nat.mul_pos hP hx.1) hgc
    have hL : 0 < (4 * x.k * c.d ^ 2) * Q := he ▸ hR
    have hk : 0 < 4 * x.k := by
      cases Nat.eq_zero_or_pos (4 * x.k) with
      | inl hz =>
        rw [hz, Nat.zero_mul, Nat.zero_mul] at hL
        exact False.elim (Nat.lt_irrefl _ hL)
      | inr hp => exact hp
    have hg : geo x ≤ geo c :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hd.2.1 2) (Nat.pow_le_pow_left hd.2.2 4)
    have hgx := geo_pos hx
    -- Distance must agree.
    have hdist : c.d = x.d := by
      cases Nat.lt_or_ge c.d x.d with
      | inr h => exact Nat.le_antisymm hd.1 h
      | inl hlt =>
        have h1 : (4 * x.k * c.d ^ 2) * Q < num x * Q :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by decide)) hk) hQ
        have hs : (4 * x.k * c.d ^ 2) * Q < (P * x.n) * geo c := by
          apply strict_cancel (c := geo x)
          have s1 := Nat.mul_lt_mul_of_pos_right h1 hgx
          have s2 := Nat.mul_le_mul_right (geo x) hb
          have s3 : P * den x * geo x ≤ (P * x.n) * geo c * geo x := by
            unfold den
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg)
          exact Nat.lt_of_lt_of_le s1 (Nat.le_trans s2 s3)
        rw [he] at hs
        exact False.elim (Nat.lt_irrefl _ hs)
    -- Geometry must agree.
    have hgeo : geo x = geo c := by
      cases Nat.lt_or_ge (geo x) (geo c) with
      | inr h => exact Nat.le_antisymm hg h
      | inl hlt =>
        have hs : (4 * x.k * c.d ^ 2) * Q < (P * x.n) * geo c := by
          apply strict_cancel (c := geo x)
          have s1 : (4 * x.k * c.d ^ 2) * Q * geo x ≤ num x * Q * geo x :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd.1 2)))
          have s2 := Nat.mul_le_mul_right (geo x) hb
          have s3 : P * den x * geo x < (P * x.n) * geo c * geo x := by
            unfold den
            rw [← Nat.mul_assoc]
            exact Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hP hx.1)) hgx
          exact Nat.lt_of_le_of_lt (Nat.le_trans s1 s2) s3
        rw [he] at hs
        exact False.elim (Nat.lt_irrefl _ hs)
    have hrho : x.rho = c.rho := by
      cases Nat.lt_or_ge x.rho c.rho with
      | inr h => exact Nat.le_antisymm hd.2.1 h
      | inl hlt =>
        have h1 : x.rho ^ 2 < c.rho ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
        have h2 : x.rho ^ 2 * x.r ^ 4 < c.rho ^ 2 * x.r ^ 4 :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos hx.2.2)
        have h3 : c.rho ^ 2 * x.r ^ 4 ≤ c.rho ^ 2 * c.r ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd.2.2 4)
        have h4 : geo x < geo c := Nat.lt_of_lt_of_le h2 h3
        rw [hgeo] at h4
        exact False.elim (Nat.lt_irrefl _ h4)
    have hr : x.r = c.r := by
      have h : x.rho ^ 2 * x.r ^ 4 = x.rho ^ 2 * c.r ^ 4 := by
        unfold geo at hgeo
        rw [← hrho] at hgeo
        exact hgeo
      have hp : 0 < x.rho ^ 2 := Nat.pow_pos hx.2.1
      exact pow_eq_cancel 4 (by decide) (Nat.eq_of_mul_eq_mul_left hp h)
    refine ⟨?_, hdist, hrho, hr⟩
    rw [hdist, ← hgeo] at he
    unfold num den
    rw [← Nat.mul_assoc]
    exact he
  · intro ⟨he, hdist, hrho, hr⟩
    have hgeo : geo x = geo c := by unfold geo; rw [hrho, hr]
    rw [hdist, ← hgeo]
    unfold num den at he
    rw [← Nat.mul_assoc] at he
    exact he

theorem weighted_eq_iff (a : Code) (rest : List Code) (c : Code) (P Q : Nat)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hb : ∀ x, x ∈ a :: rest → num x * Q ≤ P * den x)
    (hd : ∀ x, x ∈ a :: rest → Dominates c x) :
    (4 * (combine a rest).k * c.d ^ 2) * Q =
        (P * (combine a rest).n) * geo c ↔
      ∀ x, x ∈ a :: rest →
        (4 * x.k * c.d ^ 2) * Q = (P * x.n) * geo c := by
  constructor
  · intro he x hx
    have hle := component c x P Q (geo_pos (hv x hx)) (hd x hx) (hb x hx)
    cases Nat.lt_or_ge ((4 * x.k * c.d ^ 2) * Q) ((P * x.n) * geo c) with
    | inl hlt =>
      have hs := weighted_strict a rest c P Q hv hb hd ⟨x, hx, hlt⟩
      rw [he] at hs
      exact False.elim (Nat.lt_irrefl _ hs)
    | inr hge => exact Nat.le_antisymm hle hge
  · intro he
    induction rest generalizing a with
    | nil => exact he a (List.Mem.head _)
    | cons b bs ih =>
      change (4 * (a.k + (combine b bs).k) * c.d ^ 2) * Q =
        (P * (a.n + (combine b bs).n)) * geo c
      rw [expand_left, expand_right, he a (List.Mem.head _),
        ih b (fun x hx => hv x (List.Mem.tail _ hx))
          (fun x hx => hb x (List.Mem.tail _ hx))
          (fun x hx => hd x (List.Mem.tail _ hx))
          (fun x hx => he x (List.Mem.tail _ hx))]

/-- Full equality criterion. The zero-score case is the only exception to
requiring every component to agree on score, distance, layers and radius. -/
theorem combine_eq_iff (a : Code) (rest : List Code) (P Q : Nat)
    (hv : ∀ x, x ∈ a :: rest → Valid x) (hQ : 0 < Q)
    (hb : ∀ x, x ∈ a :: rest → num x * Q ≤ P * den x) :
    num (combine a rest) * Q = P * den (combine a rest) ↔
      P = 0 ∨ ∀ x, x ∈ a :: rest →
        num x * Q = P * den x ∧
        (combine a rest).d = x.d ∧
        x.rho = (combine a rest).rho ∧
        x.r = (combine a rest).r := by
  cases Nat.eq_zero_or_pos P with
  | inl hp =>
    subst hp
    have h := combine_upper a rest 0 Q hv hb
    rw [Nat.zero_mul] at h ⊢
    exact ⟨fun _ => Or.inl rfl, fun _ => Nat.eq_zero_of_le_zero h⟩
  | inr hp =>
    have hw := weighted_eq_iff a rest (combine a rest) P Q hv hb
      (combine_dominates a rest)
    have he : P * den (combine a rest) =
        (P * (combine a rest).n) * geo (combine a rest) :=
      (Nat.mul_assoc _ _ _).symm
    rw [he]
    change (4 * (combine a rest).k * (combine a rest).d ^ 2) * Q = _ ↔ _
    rw [hw]
    constructor
    · intro h
      exact Or.inr (fun x hx =>
        (component_eq_iff _ x P Q (hv x hx) hp hQ
          (combine_dominates a rest x hx) (hb x hx)).mp (h x hx))
    · intro h
      cases h with
      | inl hz => exact False.elim (Nat.ne_of_gt hp hz)
      | inr h =>
        exact fun x hx =>
          (component_eq_iff _ x P Q (hv x hx) hp hQ
            (combine_dominates a rest x hx) (hb x hx)).mpr (h x hx)

end N

namespace Q

/-- Rational parameters; n and k may in particular be natural numbers. -/
structure Code where
  n : Rat
  k : Rat
  d : Rat
  rho : Rat
  r : Rat
  deriving DecidableEq, Repr

def geo (c : Code) : Rat := c.rho ^ 2 * c.r ^ 4
def g (c : Code) : Rat := (4 * c.k * c.d ^ 2) / (c.n * c.rho ^ 2 * c.r ^ 4)

def Valid (c : Code) : Prop :=
  0 < c.n ∧ 0 ≤ c.k ∧ 0 ≤ c.d ∧ 0 < c.rho ∧ 0 < c.r

def merge (a b : Code) : Code :=
  ⟨a.n + b.n, a.k + b.k, min a.d b.d, max a.rho b.rho, max a.r b.r⟩

def combine (a : Code) : List Code → Code
  | [] => a
  | b :: bs => merge a (combine b bs)

def maxScore (a : Code) : List Code → Rat
  | [] => g a
  | b :: bs => max (g a) (maxScore b bs)

def Dominates (c x : Code) : Prop := c.d ≤ x.d ∧ x.rho ≤ c.rho ∧ x.r ≤ c.r

theorem min_left (a b : Rat) : min a b ≤ a := by
  rw [Rat.min_def]; split <;> grind
theorem min_right (a b : Rat) : min a b ≤ b := by
  rw [Rat.min_def]; split <;> grind
theorem max_left (a b : Rat) : a ≤ max a b := by
  rw [Rat.max_def]; split <;> grind
theorem max_right (a b : Rat) : b ≤ max a b := by
  rw [Rat.max_def]; split <;> grind
theorem max_upper {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  rw [Rat.max_def]; split <;> grind

theorem mul_mono {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc)
    (Rat.mul_le_mul_of_nonneg_left h2 hb)

theorem pow_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) (i : Nat) : a ^ i ≤ b ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mul_mono ih h (Rat.pow_nonneg (Rat.le_trans ha h)) ha

theorem pow_strict {a b : Rat} (ha : 0 ≤ a) (h : a < b) (i : Nat) (hi : i ≠ 0) :
    a ^ i < b ^ i := by
  cases i with
  | zero => exact False.elim (hi rfl)
  | succ i =>
    rw [Rat.pow_succ, Rat.pow_succ]
    have hb : 0 < b := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_right (pow_mono ha (Rat.le_of_lt h) i) ha
    have h2 := Rat.mul_lt_mul_of_pos_left h (Rat.pow_pos (n := i) hb)
    grind

theorem div_le {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at this
  · intro h
    apply Rat.not_lt.mp
    intro hlt
    have := (Rat.lt_div_iff hb).mp hlt
    grind

theorem div_eq {a b c : Rat} (hb : 0 < b) : a / b = c ↔ a = c * b := by
  constructor
  · intro h
    rw [← h, Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  · intro h
    apply Rat.le_antisymm
    · exact (div_le hb).mpr (by grind)
    · apply Rat.not_lt.mp
      intro hlt
      have := (Rat.div_lt_iff hb).mp hlt
      grind

theorem geo_pos {c : Code} (h : Valid c) : 0 < geo c :=
  Rat.mul_pos (Rat.pow_pos h.2.2.2.1) (Rat.pow_pos h.2.2.2.2)

theorem den_eq (c : Code) : c.n * c.rho ^ 2 * c.r ^ 4 = c.n * geo c := by
  unfold geo; grind

theorem den_pos {c : Code} (h : Valid c) : 0 < c.n * c.rho ^ 2 * c.r ^ 4 := by
  rw [den_eq]; exact Rat.mul_pos h.1 (geo_pos h)

theorem g_le_iff {c : Code} (h : Valid c) (M : Rat) :
    g c ≤ M ↔ 4 * c.k * c.d ^ 2 ≤ (M * c.n) * geo c := by
  unfold g
  rw [div_le (den_pos h), den_eq]
  grind

theorem g_lt_iff {c : Code} (h : Valid c) (M : Rat) :
    g c < M ↔ 4 * c.k * c.d ^ 2 < (M * c.n) * geo c := by
  unfold g
  rw [Rat.div_lt_iff (den_pos h), den_eq]
  grind

theorem g_eq_iff {c : Code} (h : Valid c) (M : Rat) :
    g c = M ↔ 4 * c.k * c.d ^ 2 = (M * c.n) * geo c := by
  unfold g
  rw [div_eq (den_pos h), den_eq]
  grind

theorem g_nonneg {c : Code} (h : Valid c) : 0 ≤ g c := by
  apply Rat.not_lt.mp
  intro hlt
  have h1 : 4 * c.k * c.d ^ 2 < 0 * (c.n * c.rho ^ 2 * c.r ^ 4) :=
    (Rat.div_lt_iff (den_pos h)).mp hlt
  have h2 : 0 ≤ 4 * c.k * c.d ^ 2 :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) h.2.1) (Rat.pow_nonneg h.2.2.1)
  grind

theorem merge_valid {a b : Code} (ha : Valid a) (hb : Valid b) : Valid (merge a b) := by
  obtain ⟨an, ak, ad, arho, ar⟩ := ha
  obtain ⟨bn, bk, bd, _, _⟩ := hb
  have h1 := max_left a.rho b.rho
  have h2 := max_left a.r b.r
  change 0 < a.n + b.n ∧ 0 ≤ a.k + b.k ∧ 0 ≤ min a.d b.d ∧
    0 < max a.rho b.rho ∧ 0 < max a.r b.r
  refine ⟨by grind, by grind, ?_, by grind, by grind⟩
  rw [Rat.min_def]; split <;> assumption

theorem combine_valid (a : Code) (rest : List Code)
    (h : ∀ x, x ∈ a :: rest → Valid x) : Valid (combine a rest) := by
  induction rest generalizing a with
  | nil => exact h a (List.Mem.head _)
  | cons b bs ih =>
    exact merge_valid (h a (List.Mem.head _))
      (ih b (fun x hx => h x (List.Mem.tail _ hx)))

theorem combine_dominates (a : Code) (rest : List Code) :
    ∀ x, x ∈ a :: rest → Dominates (combine a rest) x := by
  induction rest generalizing a with
  | nil =>
    intro x hx
    cases hx with
    | head => exact ⟨Rat.le_refl, Rat.le_refl, Rat.le_refl⟩
    | tail _ h => cases h
  | cons b bs ih =>
    intro x hx
    cases hx with
    | head => exact ⟨min_left _ _, max_left _ _, max_left _ _⟩
    | tail _ hx =>
      have ht := ih b x hx
      exact ⟨Rat.le_trans (min_right _ _) ht.1,
        Rat.le_trans ht.2.1 (max_right _ _),
        Rat.le_trans ht.2.2 (max_right _ _)⟩

theorem le_maxScore (a : Code) (rest : List Code) :
    ∀ x, x ∈ a :: rest → g x ≤ maxScore a rest := by
  induction rest generalizing a with
  | nil =>
    intro x hx
    cases hx with
    | head => exact Rat.le_refl
    | tail _ h => cases h
  | cons b bs ih =>
    intro x hx
    cases hx with
    | head => exact max_left _ _
    | tail _ hx => exact Rat.le_trans (ih b x hx) (max_right _ _)

theorem maxScore_attained (a : Code) (rest : List Code) :
    ∃ x, x ∈ a :: rest ∧ g x = maxScore a rest := by
  induction rest generalizing a with
  | nil => exact ⟨a, List.Mem.head _, rfl⟩
  | cons b bs ih =>
    obtain ⟨x, hx, he⟩ := ih b
    change ∃ x, x ∈ a :: b :: bs ∧ g x = max (g a) (maxScore b bs)
    rw [Rat.max_def]
    split
    · exact ⟨x, List.Mem.tail _ hx, he⟩
    · exact ⟨a, List.Mem.head _, rfl⟩

theorem geo_mono {c x : Code} (hx : Valid x) (hd : Dominates c x) :
    geo x ≤ geo c :=
  mul_mono
    (pow_mono (Rat.le_of_lt hx.2.2.2.1) hd.2.1 2)
    (pow_mono (Rat.le_of_lt hx.2.2.2.2) hd.2.2 4)
    (Rat.pow_nonneg (Rat.le_trans (Rat.le_of_lt hx.2.2.2.1) hd.2.1))
    (Rat.pow_nonneg (Rat.le_of_lt hx.2.2.2.2))

/-- The three-step chain underlying every component comparison. -/
theorem chain (c x : Code) (M : Rat) (hc : 0 ≤ c.d) (hx : Valid x)
    (hM : 0 ≤ M) (hd : Dominates c x) (hb : g x ≤ M) :
    (4 * x.k * c.d ^ 2) * geo x ≤ (4 * x.k * x.d ^ 2) * geo x ∧
    (4 * x.k * x.d ^ 2) * geo x ≤ ((M * x.n) * geo x) * geo x ∧
    ((M * x.n) * geo x) * geo x ≤ ((M * x.n) * geo c) * geo x := by
  have hgx := Rat.le_of_lt (geo_pos hx)
  have h4 : 0 ≤ 4 * x.k := Rat.mul_nonneg (by decide) hx.2.1
  have hMn : 0 ≤ M * x.n := Rat.mul_nonneg hM (Rat.le_of_lt hx.1)
  exact ⟨Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (pow_mono hc hd.1 2) h4) hgx,
    Rat.mul_le_mul_of_nonneg_right ((g_le_iff hx M).mp hb) hgx,
    Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (geo_mono hx hd) hMn) hgx⟩

theorem component (c x : Code) (M : Rat) (hc : 0 ≤ c.d) (hx : Valid x)
    (hM : 0 ≤ M) (hd : Dominates c x) (hb : g x ≤ M) :
    4 * x.k * c.d ^ 2 ≤ (M * x.n) * geo c := by
  obtain ⟨h1, h2, h3⟩ := chain c x M hc hx hM hd hb
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans h1 (Rat.le_trans h2 h3)) (geo_pos hx)

theorem component_strict (c x : Code) (M : Rat) (hc : 0 ≤ c.d) (hx : Valid x)
    (hM : 0 ≤ M) (hd : Dominates c x) (hb : g x < M) :
    4 * x.k * c.d ^ 2 < (M * x.n) * geo c := by
  obtain ⟨h1, _, h3⟩ := chain c x M hc hx hM hd (Rat.le_of_lt hb)
  have h2 := Rat.mul_lt_mul_of_pos_right ((g_lt_iff hx M).mp hb) (geo_pos hx)
  have h : (4 * x.k * c.d ^ 2) * geo x < ((M * x.n) * geo c) * geo x := by grind
  exact Rat.lt_of_mul_lt_mul_right h (Rat.le_of_lt (geo_pos hx))

theorem weighted_upper (a : Code) (rest : List Code) (c : Code) (M : Rat)
    (hc : 0 ≤ c.d) (hM : 0 ≤ M)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hb : ∀ x, x ∈ a :: rest → g x ≤ M)
    (hd : ∀ x, x ∈ a :: rest → Dominates c x) :
    4 * (combine a rest).k * c.d ^ 2 ≤ (M * (combine a rest).n) * geo c := by
  induction rest generalizing a with
  | nil =>
    exact component c a M hc (hv a (List.Mem.head _)) hM
      (hd a (List.Mem.head _)) (hb a (List.Mem.head _))
  | cons b bs ih =>
    have h1 := component c a M hc (hv a (List.Mem.head _)) hM
      (hd a (List.Mem.head _)) (hb a (List.Mem.head _))
    have h2 := ih b (fun x hx => hv x (List.Mem.tail _ hx))
      (fun x hx => hb x (List.Mem.tail _ hx))
      (fun x hx => hd x (List.Mem.tail _ hx))
    change 4 * (a.k + (combine b bs).k) * c.d ^ 2 ≤
      (M * (a.n + (combine b bs).n)) * geo c
    grind

theorem max_nonneg (a : Code) (rest : List Code)
    (hv : ∀ x, x ∈ a :: rest → Valid x) : 0 ≤ maxScore a rest :=
  Rat.le_trans (g_nonneg (hv a (List.Mem.head _)))
    (le_maxScore a rest a (List.Mem.head _))

theorem combine_upper (a : Code) (rest : List Code) (M : Rat) (hM : 0 ≤ M)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hb : ∀ x, x ∈ a :: rest → g x ≤ M) :
    g (combine a rest) ≤ M := by
  have hc := combine_valid a rest hv
  exact (g_le_iff hc M).mpr
    (weighted_upper a rest (combine a rest) M hc.2.2.1 hM hv hb
      (combine_dominates a rest))

/-- General finite nonempty collection, over the rationals. -/
theorem list_bound (a : Code) (rest : List Code)
    (hv : ∀ x, x ∈ a :: rest → Valid x) :
    g (combine a rest) ≤ maxScore a rest :=
  combine_upper a rest _ (max_nonneg a rest hv) hv (le_maxScore a rest)

theorem pair_valid {a b : Code} (ha : Valid a) (hb : Valid b) :
    ∀ x, x ∈ [a, b] → Valid x := by
  intro x hx
  cases hx with
  | head => exact ha
  | tail _ hx =>
    cases hx with
    | head => exact hb
    | tail _ hx => cases hx

/-- Two blocks, over the rationals. -/
theorem two_bound (a b : Code) (ha : Valid a) (hb : Valid b) :
    g (merge a b) ≤ max (g a) (g b) :=
  list_bound a [b] (pair_valid ha hb)

theorem weighted_strict (a : Code) (rest : List Code) (c : Code) (M : Rat)
    (hc : 0 ≤ c.d) (hM : 0 ≤ M)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hb : ∀ x, x ∈ a :: rest → g x ≤ M)
    (hd : ∀ x, x ∈ a :: rest → Dominates c x)
    (hs : ∃ x, x ∈ a :: rest ∧ 4 * x.k * c.d ^ 2 < (M * x.n) * geo c) :
    4 * (combine a rest).k * c.d ^ 2 < (M * (combine a rest).n) * geo c := by
  induction rest generalizing a with
  | nil =>
    obtain ⟨x, hx, hs⟩ := hs
    cases hx with
    | head => exact hs
    | tail _ h => cases h
  | cons b bs ih =>
    have hv' : ∀ x, x ∈ b :: bs → Valid x := fun x hx => hv x (List.Mem.tail _ hx)
    have hb' : ∀ x, x ∈ b :: bs → g x ≤ M := fun x hx => hb x (List.Mem.tail _ hx)
    have hd' : ∀ x, x ∈ b :: bs → Dominates c x :=
      fun x hx => hd x (List.Mem.tail _ hx)
    change 4 * (a.k + (combine b bs).k) * c.d ^ 2 <
      (M * (a.n + (combine b bs).n)) * geo c
    obtain ⟨x, hx, hs⟩ := hs
    cases hx with
    | head =>
      have h2 := weighted_upper b bs c M hc hM hv' hb' hd'
      grind
    | tail _ hx =>
      have h1 := component c a M hc (hv a (List.Mem.head _)) hM
        (hd a (List.Mem.head _)) (hb a (List.Mem.head _))
      have h2 := ih b hv' hb' hd' ⟨x, hx, hs⟩
      grind

/-- Any component strictly below the highest score makes the combination strict. -/
theorem list_strict (a : Code) (rest : List Code)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hs : ∃ x, x ∈ a :: rest ∧ g x < maxScore a rest) :
    g (combine a rest) < maxScore a rest := by
  obtain ⟨x, hx, hs⟩ := hs
  have hc := combine_valid a rest hv
  have hM := max_nonneg a rest hv
  apply (g_lt_iff hc _).mpr
  exact weighted_strict a rest (combine a rest) _ hc.2.2.1 hM hv
    (le_maxScore a rest) (combine_dominates a rest)
    ⟨x, hx, component_strict _ x _ hc.2.2.1 (hv x hx) hM
      (combine_dominates a rest x hx) hs⟩

theorem two_strict (a b : Code) (ha : Valid a) (hb : Valid b)
    (hne : g a ≠ g b) : g (merge a b) < max (g a) (g b) := by
  apply list_strict a [b] (pair_valid ha hb)
  change ∃ x, x ∈ [a, b] ∧ g x < max (g a) (g b)
  rw [Rat.max_def]
  split
  · exact ⟨a, List.Mem.head _, by grind⟩
  · exact ⟨b, List.Mem.tail _ (List.Mem.head _), by grind⟩

theorem component_eq_iff (c x : Code) (M : Rat) (hc : 0 ≤ c.d) (hx : Valid x)
    (hM : 0 < M) (hd : Dominates c x) (hb : g x ≤ M) :
    4 * x.k * c.d ^ 2 = (M * x.n) * geo c ↔
      g x = M ∧ c.d = x.d ∧ x.rho = c.rho ∧ x.r = c.r := by
  have hM0 := Rat.le_of_lt hM
  have hgx := geo_pos hx
  constructor
  · intro he
    obtain ⟨h1, h2, h3⟩ := chain c x M hc hx hM0 hd hb
    have he' : (4 * x.k * c.d ^ 2) * geo x = ((M * x.n) * geo c) * geo x := by rw [he]
    have e1 : (4 * x.k * c.d ^ 2) * geo x = (4 * x.k * x.d ^ 2) * geo x := by grind
    have e2 : (4 * x.k * x.d ^ 2) * geo x = ((M * x.n) * geo x) * geo x := by grind
    have e3 : ((M * x.n) * geo x) * geo x = ((M * x.n) * geo c) * geo x := by grind
    have cancel : ∀ {u v : Rat}, u * geo x = v * geo x → u = v := by
      intro u v huv
      apply Rat.le_antisymm
      · exact Rat.le_of_mul_le_mul_right (by grind) hgx
      · exact Rat.le_of_mul_le_mul_right (by grind) hgx
    have f1 := cancel e1
    have f2 := cancel e2
    have f3 := cancel e3
    have hMn : 0 < M * x.n := Rat.mul_pos hM hx.1
    have hgc : 0 < geo c :=
      Rat.mul_pos
        (Rat.pow_pos (show 0 < c.rho by have := hx.2.2.2.1; have := hd.2.1; grind))
        (Rat.pow_pos (show 0 < c.r by have := hx.2.2.2.2; have := hd.2.2; grind))
    have hpos : 0 < 4 * x.k * c.d ^ 2 := by rw [he]; exact Rat.mul_pos hMn hgc
    have hk : 0 < 4 * x.k := by
      have hk0 : 0 ≤ 4 * x.k := Rat.mul_nonneg (by decide) hx.2.1
      grind
    have hdist : c.d = x.d := by
      apply Rat.le_antisymm hd.1
      apply Rat.not_lt.mp
      intro hlt
      have := Rat.mul_lt_mul_of_pos_left (pow_strict hc hlt 2 (by decide)) hk
      grind
    have hrho : x.rho = c.rho := by
      apply Rat.le_antisymm hd.2.1
      apply Rat.not_lt.mp
      intro hlt
      have p1 := pow_strict (Rat.le_of_lt hx.2.2.2.1) hlt 2 (by decide)
      have p2 := pow_mono (Rat.le_of_lt hx.2.2.2.2) hd.2.2 4
      have xr : 0 < x.r ^ 4 := Rat.pow_pos hx.2.2.2.2
      have crho : 0 ≤ c.rho ^ 2 :=
        Rat.pow_nonneg (Rat.le_trans (Rat.le_of_lt hx.2.2.2.1) hd.2.1)
      have s1 := Rat.mul_lt_mul_of_pos_right p1 xr
      have s2 := Rat.mul_le_mul_of_nonneg_left p2 crho
      have s3 : geo x < geo c := by unfold geo; grind
      have := Rat.mul_lt_mul_of_pos_left s3 hMn
      grind
    have hr : x.r = c.r := by
      apply Rat.le_antisymm hd.2.2
      apply Rat.not_lt.mp
      intro hlt
      have p1 := pow_strict (Rat.le_of_lt hx.2.2.2.2) hlt 4 (by decide)
      have s1 := Rat.mul_lt_mul_of_pos_left p1 (Rat.pow_pos (n := 2) hx.2.2.2.1)
      have s3 : geo x < geo c := by unfold geo; rw [← hrho]; exact s1
      have := Rat.mul_lt_mul_of_pos_left s3 hMn
      grind
    exact ⟨(g_eq_iff hx M).mpr f2, hdist, hrho, hr⟩
  · intro ⟨hg, hdist, hrho, hr⟩
    have hgeo : geo x = geo c := by unfold geo; rw [hrho, hr]
    rw [hdist, ← hgeo]
    exact (g_eq_iff hx M).mp hg

theorem weighted_eq_iff (a : Code) (rest : List Code) (c : Code) (M : Rat)
    (hc : 0 ≤ c.d) (hM : 0 ≤ M)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hb : ∀ x, x ∈ a :: rest → g x ≤ M)
    (hd : ∀ x, x ∈ a :: rest → Dominates c x) :
    4 * (combine a rest).k * c.d ^ 2 = (M * (combine a rest).n) * geo c ↔
      ∀ x, x ∈ a :: rest → 4 * x.k * c.d ^ 2 = (M * x.n) * geo c := by
  constructor
  · intro he x hx
    have hle := component c x M hc (hv x hx) hM (hd x hx) (hb x hx)
    apply Rat.le_antisymm hle
    apply Rat.not_lt.mp
    intro hlt
    have hs := weighted_strict a rest c M hc hM hv hb hd ⟨x, hx, hlt⟩
    grind
  · intro he
    induction rest generalizing a with
    | nil => exact he a (List.Mem.head _)
    | cons b bs ih =>
      have h1 := he a (List.Mem.head _)
      have h2 := ih b (fun x hx => hv x (List.Mem.tail _ hx))
        (fun x hx => hb x (List.Mem.tail _ hx))
        (fun x hx => hd x (List.Mem.tail _ hx))
        (fun x hx => he x (List.Mem.tail _ hx))
      change 4 * (a.k + (combine b bs).k) * c.d ^ 2 =
        (M * (a.n + (combine b bs).n)) * geo c
      grind

/-- Equality holds exactly when the maximum is zero, or every component has
the maximum score and the same distance, layer count and radius. -/
theorem list_eq_iff (a : Code) (rest : List Code)
    (hv : ∀ x, x ∈ a :: rest → Valid x) :
    g (combine a rest) = maxScore a rest ↔
      maxScore a rest = 0 ∨
      ∀ x, x ∈ a :: rest →
        g x = maxScore a rest ∧
        (combine a rest).d = x.d ∧
        x.rho = (combine a rest).rho ∧
        x.r = (combine a rest).r := by
  have hc := combine_valid a rest hv
  have hM := max_nonneg a rest hv
  by_cases hz : maxScore a rest = 0
  · constructor
    · intro _; exact Or.inl hz
    · intro _
      apply Rat.le_antisymm (list_bound a rest hv)
      rw [hz]
      exact g_nonneg hc
  · have hp : 0 < maxScore a rest := by grind
    rw [g_eq_iff hc, weighted_eq_iff a rest (combine a rest) _ hc.2.2.1 hM hv
      (le_maxScore a rest) (combine_dominates a rest)]
    constructor
    · intro h
      exact Or.inr (fun x hx =>
        (component_eq_iff _ x _ hc.2.2.1 (hv x hx) hp
          (combine_dominates a rest x hx) (le_maxScore a rest x hx)).mp (h x hx))
    · intro h x hx
      cases h with
      | inl h0 => exact False.elim (hz h0)
      | inr h =>
        exact (component_eq_iff _ x _ hc.2.2.1 (hv x hx) hp
          (combine_dominates a rest x hx) (le_maxScore a rest x hx)).mpr (h x hx)

/-- A connected code beating every individual component also beats their combination. -/
theorem connected_exception (a : Code) (rest : List Code) (G : Rat)
    (hv : ∀ x, x ∈ a :: rest → Valid x)
    (hG : ∀ x, x ∈ a :: rest → g x < G) :
    g (combine a rest) < G := by
  obtain ⟨x, hx, he⟩ := maxScore_attained a rest
  have h1 := list_bound a rest hv
  have h2 := hG x hx
  grind

end Q


namespace Q

/-- Cast a natural-number code to rational parameters. -/
def ofNat (c : N.Code) : Code :=
  ⟨c.n, c.k, c.d, c.rho, c.r⟩

theorem cast_min (a b : Nat) : ((min a b : Nat) : Rat) = min (a : Rat) b := by
  rw [Rat.min_def]
  by_cases h : a ≤ b
  · have h' : (a : Rat) ≤ b := Rat.natCast_le_natCast.mpr h
    rw [ite_eq_left h', Nat.min_eq_left h]
  · have h' : ¬ (a : Rat) ≤ b := fun hh => h (Rat.natCast_le_natCast.mp hh)
    rw [ite_eq_right h', Nat.min_eq_right (by omega)]

theorem cast_max (a b : Nat) : ((max a b : Nat) : Rat) = max (a : Rat) b := by
  rw [Rat.max_def]
  by_cases h : a ≤ b
  · have h' : (a : Rat) ≤ b := Rat.natCast_le_natCast.mpr h
    rw [ite_eq_left h', Nat.max_eq_right h]
  · have h' : ¬ (a : Rat) ≤ b := fun hh => h (Rat.natCast_le_natCast.mp hh)
    rw [ite_eq_right h', Nat.max_eq_left (by omega)]

theorem ofNat_combine (a : N.Code) (rest : List N.Code) :
    ofNat (N.combine a rest) = combine (ofNat a) (rest.map ofNat) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [N.combine, combine, List.map_cons]
    rw [← ih b]
    simp [ofNat, N.merge, merge, cast_min, cast_max, Rat.natCast_add]

theorem ofNat_valid {c : N.Code} (h : N.Valid c) : Valid (ofNat c) :=
  ⟨Rat.natCast_pos.mpr h.1, Rat.natCast_nonneg, Rat.natCast_nonneg,
   Rat.natCast_pos.mpr h.2.1, Rat.natCast_pos.mpr h.2.2⟩

/-- Rational statement for the same natural-number data as the cross-multiplied theorem. -/
theorem nat_list_bound (a : N.Code) (rest : List N.Code)
    (hv : ∀ x, x ∈ a :: rest → N.Valid x) :
    g (ofNat (N.combine a rest)) ≤ maxScore (ofNat a) (rest.map ofNat) := by
  rw [ofNat_combine]
  apply list_bound
  intro x hx
  cases hx with
  | head => exact ofNat_valid (hv a (List.Mem.head _))
  | tail _ hx =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ofNat_valid (hv y (List.Mem.tail _ hy))

/-- Equal positive scores need not be preserved when the geometry differs. -/
theorem equal_scores_different_geometry :
    let a : Code := ⟨1, 1, 1, 1, 1⟩
    let b : Code := ⟨1, 16, 1, 1, 2⟩
    g a = g b ∧ g (merge a b) < max (g a) (g b) := by
  decide +kernel

/-- Zero scores are an exception to the equality criterion. -/
theorem zero_scores_different_geometry :
    let a : Code := ⟨1, 0, 1, 1, 1⟩
    let b : Code := ⟨1, 0, 2, 2, 2⟩
    g (merge a b) = max (g a) (g b) := by
  decide +kernel

def gSquared (n k d rho r2 : Rat) : Rat := (4 * k * d ^ 2) / (n * rho ^ 2 * r2 ^ 2)

/-- Exact scores for the side-by-side combinations in the comment.
The connected PR #18336 score below uses the idealized radius 1. -/
theorem comment_scores :
    gSquared 657 234 4 2 20 = 26 / 1825 ∧
    gSquared 984 366 4 2 40 = 61 / 16400 ∧
    gSquared 984 366 4 2 40 < gSquared 986 220 4 2 1 := by
  unfold gSquared
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq (by decide +kernel)]
    decide +kernel
  · rw [div_eq (by decide +kernel)]
    decide +kernel
  · decide +kernel

end Q

-- Radii stored as their squares, so that radii such as √20 and √40 are exact.
-- The score is 4 k d² / (n ρ² (r²)²).
namespace SQ

def g (c : Q.Code) : Rat := (4 * c.k * c.d ^ 2) / (c.n * c.rho ^ 2 * c.r ^ 2)

def maxScore (a : Q.Code) : List Q.Code → Rat
  | [] => g a
  | b :: bs => max (g a) (maxScore b bs)

theorem den_pos {c : Q.Code} (h : Q.Valid c) : 0 < c.n * c.rho ^ 2 * c.r ^ 2 :=
  Rat.mul_pos (Rat.mul_pos h.1 (Rat.pow_pos h.2.2.2.1)) (Rat.pow_pos h.2.2.2.2)

theorem le_maxScore (a : Q.Code) (rest : List Q.Code) :
    ∀ x, x ∈ a :: rest → g x ≤ maxScore a rest := by
  induction rest generalizing a with
  | nil =>
    intro x hx
    cases hx with
    | head => exact Rat.le_refl
    | tail _ h => cases h
  | cons b bs ih =>
    intro x hx
    cases hx with
    | head => exact Q.max_left _ _
    | tail _ hx => exact Rat.le_trans (ih b x hx) (Q.max_right _ _)

theorem nonneg {c : Q.Code} (h : Q.Valid c) : 0 ≤ g c := by
  apply Rat.not_lt.mp
  intro hlt
  have h1 := (Rat.div_lt_iff (den_pos h)).mp hlt
  have h2 : 0 ≤ 4 * c.k * c.d ^ 2 :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) h.2.1) (Rat.pow_nonneg h.2.2.1)
  grind

theorem weighted (a : Q.Code) (rest : List Q.Code) (c : Q.Code) (M : Rat)
    (hc : 0 ≤ c.d) (hM : 0 ≤ M)
    (hv : ∀ x, x ∈ a :: rest → Q.Valid x)
    (hb : ∀ x, x ∈ a :: rest → g x ≤ M)
    (hd : ∀ x, x ∈ a :: rest → Q.Dominates c x) :
    4 * (Q.combine a rest).k * c.d ^ 2 ≤
      M * ((Q.combine a rest).n * c.rho ^ 2 * c.r ^ 2) := by
  have comp : ∀ x, Q.Valid x → g x ≤ M → Q.Dominates c x →
      4 * x.k * c.d ^ 2 ≤ M * (x.n * c.rho ^ 2 * c.r ^ 2) := by
    intro x hx hbx hdx
    let gx := x.rho ^ 2 * x.r ^ 2
    let gc := c.rho ^ 2 * c.r ^ 2
    have hgx : 0 < gx := Rat.mul_pos (Rat.pow_pos hx.2.2.2.1) (Rat.pow_pos hx.2.2.2.2)
    have hgeo : gx ≤ gc :=
      Q.mul_mono
        (Q.pow_mono (Rat.le_of_lt hx.2.2.2.1) hdx.2.1 2)
        (Q.pow_mono (Rat.le_of_lt hx.2.2.2.2) hdx.2.2 2)
        (Rat.pow_nonneg (Rat.le_trans (Rat.le_of_lt hx.2.2.2.1) hdx.2.1))
        (Rat.pow_nonneg (Rat.le_of_lt hx.2.2.2.2))
    have hb' : 4 * x.k * x.d ^ 2 ≤ M * (x.n * gx) := by
      have := (Q.div_le (den_pos hx)).mp hbx
      unfold gx
      grind
    have h1 : 4 * x.k * c.d ^ 2 ≤ 4 * x.k * x.d ^ 2 :=
      Rat.mul_le_mul_of_nonneg_left (Q.pow_mono hc hdx.1 2)
        (Rat.mul_nonneg (by decide) hx.2.1)
    have h2 : M * (x.n * gx) ≤ M * (x.n * gc) :=
      Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_left hgeo (Rat.le_of_lt hx.1)) hM
    have h3 : 4 * x.k * c.d ^ 2 ≤ M * (x.n * gc) :=
      Rat.le_trans h1 (Rat.le_trans hb' h2)
    unfold gc at h3
    grind
  induction rest generalizing a with
  | nil =>
    exact comp a (hv a (List.Mem.head _)) (hb a (List.Mem.head _))
      (hd a (List.Mem.head _))
  | cons b bs ih =>
    have h1 := comp a (hv a (List.Mem.head _)) (hb a (List.Mem.head _))
      (hd a (List.Mem.head _))
    have h2 := ih b (fun x hx => hv x (List.Mem.tail _ hx))
      (fun x hx => hb x (List.Mem.tail _ hx))
      (fun x hx => hd x (List.Mem.tail _ hx))
    change 4 * (a.k + (Q.combine b bs).k) * c.d ^ 2 ≤
      M * ((a.n + (Q.combine b bs).n) * c.rho ^ 2 * c.r ^ 2)
    grind

theorem list_bound (a : Q.Code) (rest : List Q.Code)
    (hv : ∀ x, x ∈ a :: rest → Q.Valid x) :
    g (Q.combine a rest) ≤ maxScore a rest := by
  have hc := Q.combine_valid a rest hv
  have hM : 0 ≤ maxScore a rest :=
    Rat.le_trans (nonneg (hv a (List.Mem.head _)))
      (le_maxScore a rest a (List.Mem.head _))
  apply (Q.div_le (den_pos hc)).mpr
  exact weighted a rest (Q.combine a rest) _ hc.2.2.1 hM hv
    (le_maxScore a rest) (Q.combine_dominates a rest)

theorem two_bound (a b : Q.Code) (ha : Q.Valid a) (hb : Q.Valid b) :
    g (Q.merge a b) ≤ max (g a) (g b) :=
  list_bound a [b] (Q.pair_valid ha hb)

end SQ

end SideBySideGeomBound

#print axioms SideBySideGeomBound.N.list_cross
#print axioms SideBySideGeomBound.N.two_cross
#print axioms SideBySideGeomBound.N.combine_strict
#print axioms SideBySideGeomBound.N.combine_eq_iff

#print axioms SideBySideGeomBound.Q.two_bound
#print axioms SideBySideGeomBound.Q.list_bound
#print axioms SideBySideGeomBound.Q.two_strict
#print axioms SideBySideGeomBound.Q.list_strict
#print axioms SideBySideGeomBound.Q.list_eq_iff
#print axioms SideBySideGeomBound.Q.connected_exception

#print axioms SideBySideGeomBound.N.combine_upper
#print axioms SideBySideGeomBound.Q.nat_list_bound
#print axioms SideBySideGeomBound.Q.equal_scores_different_geometry
#print axioms SideBySideGeomBound.Q.zero_scores_different_geometry
#print axioms SideBySideGeomBound.Q.comment_scores
#print axioms SideBySideGeomBound.SQ.two_bound
#print axioms SideBySideGeomBound.SQ.list_bound
