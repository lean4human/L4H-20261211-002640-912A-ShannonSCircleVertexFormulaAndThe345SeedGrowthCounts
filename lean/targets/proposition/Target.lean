import Mathlib

-- Section 1 of note.tex: one step of the fixed-radius circle construction.
-- V_{n+1} = V_n ∪ {p : |p-u| = |p-v| = R for distinct u,v ∈ V_n}; the plane is ℂ.
def circleStep (R : ℝ) (V : Set ℂ) : Set ℂ :=
  V ∪ {p | ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ ‖p - u‖ = R ∧ ‖p - v‖ = R}

-- V_0 = {a, b}, R = |a - b|.
def circleV (a b : ℂ) : ℕ → Set ℂ
  | 0 => {a, b}
  | n + 1 => circleStep ‖a - b‖ (circleV a b n)

-- The six axial directions D.
def axialDirs : Set (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

-- Two-neighbor growth: retain S and adjoin each site with at least two distinct
-- neighbors in S.
def growStep (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  S ∪ {p | ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧ q₁ - p ∈ axialDirs ∧ q₂ - p ∈ axialDirs}

-- S_m(0) = {(j,0) : 0 ≤ j < m}, S_m(n+1) = growStep (S_m(n)).
def seedGrowth (m : ℕ) : ℕ → Set (ℤ × ℤ)
  | 0 => {p | ∃ j : ℕ, j < m ∧ p = ((j : ℤ), 0)}
  | n + 1 => growStep (seedGrowth m n)

-- s_m(n) = |S_m(n)|.
noncomputable def sCount (m n : ℕ) : ℕ := (seedGrowth m n).ncard

-- (c_0, c_1, c_2) = (0, 4, 2)
def shannonC (r : ℕ) : ℚ := if r = 0 then 0 else if r = 1 then 4 else 2

def wishpool_target_prop : Prop :=
  (∀ a b : ℂ, a ≠ b → ∀ n : ℕ,
      (circleV a b n).ncard = sCount 2 n ∧
      (1 ≤ n → ((circleV a b n).ncard : ℚ) =
          (3 * (n : ℚ) ^ 2 + 5 * n + shannonC (n % 3)) / 3) ∧
      (2 ≤ n → (sCount 5 n : ℚ) = (circleV a b n).ncard + 4 * n + 7)) ∧
  (∀ n : ℕ, (sCount 3 n : ℤ) =
      (n : ℤ) ^ 2 + 3 * n + (if 0 < n ∧ 3 ∣ n then 1 else 3)) ∧
  (∀ n : ℕ, (sCount 4 n : ℚ) =
      (3 * (n : ℚ) ^ 2 + 13 * n + 12 + 2 * ((n % 3 : ℕ) : ℚ)) / 3) ∧
  sCount 5 0 = 5 ∧ sCount 5 1 = 13 ∧
  (∀ n : ℕ, 2 ≤ n → (sCount 5 n : ℚ) =
      (3 * (n : ℚ) ^ 2 + 17 * n + 25 - 2 * (((n - 1) % 3 : ℕ) : ℚ)) / 3)
