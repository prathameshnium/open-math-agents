import OMAReductions.R_oeis_a230546_R1
import Mathlib

-- Step oeis-a230546.R1.H1: hypothesis H1 of reduction oeis-a230546.R1
-- Credit: @prathameshnium. Finite check for 2 ≤ n ≤ 1001.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 960497.

/-! Step oeis-a230546.R1.H1. -/

namespace OMA.Aoeis_a230546Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `982` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 982 2

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdiv
    simp only [noDiv] at h
    by_cases h1 : Nat.blt p (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with h3 | h3
        · subst h3
          exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m h3 hmm hdiv

theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  have hnd := noDiv_sound p 982 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [k, sqr0] => (decide (0 < k) && (decide (k ≤ n) && (isPrimeB (2 * k ^ 2 - 1) && decide (n - k = sqr0 * sqr0))))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := core n w

/-- `checkList n l`: entry `i` of `l` is a witness that `good (n + i) _` holds. -/
def checkList : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List (List ℕ)) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

theorem core_sound (n : ℕ) (w : List ℕ) (h : core n w = true) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (2 * k ^ 2 - 1).Prime ∧ IsSquare (n - k) := by
  unfold core at h
  split at h
  next k sqr0 =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3⟩ := h
    exact ⟨k, a0, a1, isPrimeB_sound _ a2, ⟨sqr0, a3⟩⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 2, …, 1001`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[2, 0], [2, 1], [3, 1], [4, 1], [2, 2], [3, 2], [4, 2], [8, 1], [6, 2], [2, 3], [3, 3], [4, 3], [10, 2], [6, 3], [7, 3], [8, 3], [2, 4], [3, 4], [4, 4], [17, 2], [6, 4], [7, 4], [8, 4], [21, 2], [10, 4]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 2 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[2, 5], [3, 5], [4, 5], [21, 3], [6, 5], [7, 5], [8, 5], [18, 4], [10, 5], [11, 5], [21, 4], [2, 6], [3, 6], [4, 6], [25, 4], [6, 6], [7, 6], [8, 6], [36, 3], [10, 6], [11, 6], [39, 3], [13, 6], [25, 5], [2, 7]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 27 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[3, 7], [4, 7], [18, 6], [6, 7], [7, 7], [8, 7], [22, 6], [10, 7], [11, 7], [25, 6], [13, 7], [38, 5], [15, 7], [49, 4], [2, 8], [3, 8], [4, 8], [69, 0], [6, 8], [7, 8], [8, 8], [24, 7], [10, 8], [11, 8], [76, 0]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 52 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[13, 8], [42, 6], [15, 8], [64, 4], [17, 8], [18, 8], [2, 9], [3, 9], [4, 9], [22, 8], [6, 9], [7, 9], [8, 9], [41, 7], [10, 9], [11, 9], [92, 1], [13, 9], [46, 7], [15, 9], [81, 4], [17, 9], [18, 9], [36, 8], [52, 7]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 77 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[2, 10], [3, 10], [4, 10], [24, 9], [6, 10], [7, 10], [8, 10], [28, 9], [10, 10], [11, 10], [63, 7], [13, 10], [50, 8], [15, 10], [52, 8], [17, 10], [18, 10], [38, 9], [39, 9], [21, 10], [22, 10], [2, 11], [3, 11], [4, 11], [45, 9]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 102 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[6, 11], [7, 11], [8, 11], [49, 9], [10, 11], [11, 11], [52, 9], [13, 11], [126, 3], [15, 11], [56, 9], [17, 11], [18, 11], [59, 9], [41, 10], [21, 11], [22, 11], [63, 9], [24, 11], [2, 12], [3, 12], [4, 12], [28, 11], [6, 12], [7, 12]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 127 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[8, 12], [137, 4], [10, 12], [11, 12], [56, 10], [13, 12], [109, 7], [15, 12], [39, 11], [17, 12], [18, 12], [42, 11], [43, 11], [21, 12], [22, 12], [46, 11], [24, 12], [25, 12], [49, 11], [2, 13], [3, 13], [4, 13], [125, 7], [6, 13], [7, 13]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 152 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[8, 13], [34, 12], [10, 13], [11, 13], [81, 10], [13, 13], [39, 12], [15, 13], [41, 12], [17, 13], [18, 13], [172, 4], [45, 12], [21, 13], [22, 13], [92, 10], [24, 13], [25, 13], [95, 10], [52, 12], [28, 13], [2, 14], [3, 14], [4, 14], [80, 11]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 177 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[6, 14], [7, 14], [8, 14], [36, 13], [10, 14], [11, 14], [39, 13], [13, 14], [41, 13], [15, 14], [43, 13], [17, 14], [18, 14], [46, 13], [95, 11], [21, 14], [22, 14], [50, 13], [24, 14], [25, 14], [141, 9], [102, 11], [28, 14], [56, 13], [126, 10]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 202 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[2, 15], [3, 15], [4, 15], [34, 14], [6, 15], [7, 15], [8, 15], [38, 14], [10, 15], [11, 15], [41, 14], [13, 15], [43, 14], [15, 15], [45, 14], [17, 15], [18, 15], [228, 4], [49, 14], [21, 15], [22, 15], [52, 14], [24, 15], [25, 15], [242, 3]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 227 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[56, 14], [28, 15], [85, 13], [59, 14], [87, 13], [113, 12], [2, 16], [3, 16], [4, 16], [36, 15], [6, 16], [7, 16], [8, 16], [69, 14], [10, 16], [11, 16], [43, 15], [13, 16], [45, 15], [15, 16], [76, 14], [17, 16], [18, 16], [50, 15], [80, 14]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 252 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[21, 16], [22, 16], [158, 11], [24, 16], [25, 16], [113, 13], [87, 14], [28, 16], [141, 12], [165, 11], [62, 15], [63, 15], [64, 15], [34, 16], [2, 17], [3, 17], [4, 17], [38, 16], [6, 17], [7, 17], [8, 17], [42, 16], [10, 17], [11, 17], [45, 16]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 277 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[13, 17], [134, 13], [15, 17], [49, 16], [17, 17], [18, 17], [52, 16], [113, 14], [21, 17], [22, 17], [56, 16], [24, 17], [25, 17], [59, 16], [91, 15], [28, 17], [62, 16], [63, 16], [64, 16], [125, 14], [126, 14], [34, 17], [155, 13], [36, 17], [2, 18]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 302 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[3, 18], [4, 18], [73, 16], [6, 18], [7, 18], [8, 18], [108, 15], [10, 18], [11, 18], [80, 16], [13, 18], [49, 17], [15, 18], [115, 15], [17, 18], [18, 18], [87, 16], [200, 12], [21, 18], [22, 18], [91, 16], [24, 18], [25, 18], [125, 15], [62, 17]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 327 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[28, 18], [64, 17], [98, 16], [186, 13], [160, 14], [132, 15], [34, 18], [134, 15], [36, 18], [165, 14], [38, 18], [2, 19], [3, 19], [4, 19], [42, 18], [6, 19], [7, 19], [8, 19], [46, 18], [10, 19], [11, 19], [49, 18], [13, 19], [179, 14], [15, 19]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 352 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[181, 14], [17, 19], [18, 19], [56, 18], [92, 17], [21, 19], [22, 19], [95, 17], [24, 19], [25, 19], [63, 18], [64, 18], [28, 19], [134, 16], [102, 17], [196, 14], [69, 18], [273, 11], [34, 19], [140, 16], [36, 19], [109, 17], [38, 19], [39, 19], [112, 17]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 377 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[2, 20], [3, 20], [4, 20], [81, 18], [6, 20], [7, 20], [8, 20], [85, 18], [10, 20], [11, 20], [291, 11], [13, 20], [125, 17], [15, 20], [92, 18], [17, 20], [18, 20], [95, 18], [59, 19], [21, 20], [22, 20], [62, 19], [24, 20], [25, 20], [102, 18]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 402 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[171, 16], [28, 20], [140, 17], [69, 19], [206, 15], [108, 18], [109, 18], [34, 20], [179, 16], [36, 20], [76, 19], [38, 20], [39, 20], [391, 7], [41, 20], [42, 20], [2, 21], [3, 21], [4, 21], [46, 20], [6, 21], [7, 21], [8, 21], [50, 20], [10, 21]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 427 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[11, 21], [92, 19], [13, 21], [199, 16], [15, 21], [232, 15], [17, 21], [18, 21], [171, 17], [137, 18], [21, 21], [22, 21], [64, 20], [24, 21], [25, 21], [143, 18], [179, 17], [28, 21], [109, 19], [435, 6], [183, 17], [73, 20], [113, 19], [34, 21], [76, 20]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 452 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[36, 21], [154, 18], [38, 21], [39, 21], [81, 20], [41, 21], [42, 21], [43, 21], [85, 20], [2, 22], [3, 22], [4, 22], [165, 18], [6, 22], [7, 22], [8, 22], [52, 21], [10, 22], [11, 22], [172, 18], [13, 22], [98, 20], [15, 22], [59, 21], [17, 22]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 477 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[18, 22], [62, 21], [63, 21], [21, 22], [22, 22], [183, 18], [24, 22], [25, 22], [69, 21], [367, 12], [28, 22], [113, 20], [73, 21], [115, 20], [155, 19], [76, 21], [34, 22], [158, 19], [36, 22], [80, 21], [38, 22], [39, 22], [200, 18], [41, 22], [42, 22]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 502 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[43, 22], [87, 21], [45, 22], [46, 22], [2, 23], [3, 23], [4, 23], [50, 22], [6, 23], [7, 23], [8, 23], [214, 18], [10, 23], [11, 23], [141, 20], [13, 23], [59, 22], [15, 23], [256, 17], [17, 23], [18, 23], [64, 22], [108, 21], [21, 23], [22, 23]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 527 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[228, 18], [24, 23], [25, 23], [155, 20], [115, 21], [28, 23], [158, 20], [118, 21], [76, 22], [200, 19], [238, 18], [34, 23], [80, 22], [36, 23], [125, 21], [38, 23], [39, 23], [85, 22], [41, 23], [42, 23], [43, 23], [132, 21], [45, 23], [46, 23], [92, 22]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 552 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[288, 17], [2, 24], [3, 24], [4, 24], [52, 23], [6, 24], [7, 24], [8, 24], [56, 23], [10, 24], [11, 24], [59, 23], [13, 24], [266, 18], [15, 24], [63, 23], [17, 24], [18, 24], [154, 21], [112, 22], [21, 24], [22, 24], [115, 22], [24, 24], [25, 24]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 577 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[73, 23], [242, 19], [28, 24], [76, 23], [165, 21], [486, 11], [487, 11], [80, 23], [34, 24], [127, 22], [36, 24], [172, 21], [38, 24], [39, 24], [87, 23], [41, 24], [42, 24], [43, 24], [91, 23], [45, 24], [46, 24], [367, 16], [95, 23], [49, 24], [50, 24]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 602 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[2, 25], [3, 25], [4, 25], [374, 16], [6, 25], [7, 25], [8, 25], [273, 19], [10, 25], [11, 25], [108, 23], [13, 25], [63, 24], [15, 25], [112, 23], [17, 25], [18, 25], [115, 23], [69, 24], [21, 25], [22, 25], [164, 22], [24, 25], [25, 25], [251, 20]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 627 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[76, 24], [28, 25], [125, 23], [126, 23], [80, 24], [81, 24], [297, 19], [34, 25], [435, 15], [36, 25], [178, 22], [38, 25], [39, 25], [181, 22], [41, 25], [42, 25], [43, 25], [140, 23], [45, 25], [46, 25], [143, 23], [232, 21], [49, 25], [50, 25], [192, 22]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 652 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[52, 25], [2, 26], [3, 26], [4, 26], [56, 25], [6, 26], [7, 26], [8, 26], [109, 24], [10, 26], [11, 26], [63, 25], [13, 26], [206, 22], [15, 26], [251, 21], [17, 26], [18, 26], [211, 22], [335, 19], [21, 26], [22, 26], [375, 18], [24, 26], [25, 26]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 677 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[126, 24], [127, 24], [28, 26], [80, 25], [81, 25], [178, 23], [132, 24], [693, 4], [34, 26], [270, 21], [36, 26], [137, 24], [38, 26], [39, 26], [91, 25], [41, 26], [42, 26], [43, 26], [95, 25], [45, 26], [46, 26], [98, 25], [363, 19], [49, 26], [50, 26]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 702 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[102, 25], [52, 26], [153, 24], [154, 24], [2, 27], [3, 27], [4, 27], [109, 25], [6, 27], [7, 27], [8, 27], [62, 26], [10, 27], [11, 27], [165, 24], [13, 27], [118, 25], [15, 27], [69, 26], [17, 27], [18, 27], [172, 24], [73, 26], [21, 27], [22, 27]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 727 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[76, 26], [24, 27], [25, 27], [179, 24], [80, 26], [28, 27], [274, 22], [134, 25], [231, 23], [85, 26], [137, 25], [34, 27], [188, 24], [36, 27], [141, 25], [38, 27], [39, 27], [573, 14], [41, 27], [42, 27], [43, 27], [197, 24], [45, 27], [46, 27], [200, 24]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 752 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[248, 23], [49, 27], [50, 27], [155, 25], [52, 27], [157, 25], [158, 25], [108, 26], [56, 27], [2, 28], [3, 28], [4, 28], [113, 26], [6, 28], [7, 28], [8, 28], [64, 27], [10, 28], [11, 28], [171, 25], [13, 28], [69, 27], [15, 28], [679, 11], [17, 28]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 777 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[18, 28], [127, 26], [179, 25], [21, 28], [22, 28], [231, 24], [24, 28], [25, 28], [81, 27], [186, 25], [28, 28], [137, 26], [85, 27], [374, 21], [87, 27], [141, 26], [34, 28], [143, 26], [36, 28], [92, 27], [38, 28], [39, 28], [95, 27], [41, 28], [42, 28]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 802 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[43, 28], [539, 17], [45, 28], [46, 28], [102, 27], [256, 24], [49, 28], [50, 28], [259, 24], [52, 28], [108, 27], [109, 27], [214, 25], [56, 28], [112, 27], [113, 27], [2, 29], [3, 29], [4, 29], [62, 28], [6, 29], [7, 29], [8, 29], [274, 24], [10, 29]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 827 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[11, 29], [69, 28], [13, 29], [126, 27], [15, 29], [73, 28], [17, 29], [18, 29], [76, 28], [132, 27], [21, 29], [22, 29], [80, 28], [24, 29], [25, 29], [242, 25], [192, 26], [28, 29], [141, 27], [87, 28], [143, 27], [197, 26], [249, 25], [34, 29], [92, 28]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 852 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[36, 29], [437, 21], [38, 29], [39, 29], [256, 25], [41, 29], [42, 29], [43, 29], [444, 21], [45, 29], [46, 29], [263, 25], [160, 27], [49, 29], [50, 29], [108, 28], [52, 29], [165, 27], [270, 25], [112, 28], [56, 29], [273, 25], [115, 28], [59, 29], [172, 27]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 877 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[2, 30], [3, 30], [4, 30], [64, 29], [6, 30], [7, 30], [8, 30], [125, 28], [10, 30], [11, 30], [183, 27], [13, 30], [73, 29], [15, 30], [132, 28], [17, 30], [18, 30], [294, 25], [295, 25], [21, 30], [22, 30], [482, 21], [24, 30], [25, 30], [85, 29]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 902 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[143, 28], [28, 30], [200, 27], [305, 25], [402, 23], [91, 29], [92, 29], [34, 30], [206, 27], [36, 30], [153, 28], [38, 30], [39, 30], [211, 27], [41, 30], [42, 30], [43, 30], [160, 28], [45, 30], [46, 30], [322, 25], [164, 28], [49, 30], [50, 30], [375, 24]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 927 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[52, 30], [112, 29], [113, 29], [171, 28], [56, 30], [228, 27], [517, 21], [59, 30], [231, 27], [232, 27], [62, 30], [2, 31], [3, 31], [4, 31], [125, 29], [6, 31], [7, 31], [8, 31], [186, 28], [10, 31], [11, 31], [73, 30], [13, 31], [134, 29], [15, 31]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 952 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[248, 27], [17, 31], [18, 31], [80, 30], [81, 30], [21, 31], [22, 31], [143, 29], [24, 31], [25, 31], [87, 30], [204, 28], [28, 31], [206, 28], [91, 30], [92, 30], [552, 21], [153, 29], [34, 31], [155, 29], [36, 31], [98, 30], [38, 31], [39, 31], [160, 29]]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 977 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `2 ≤ n ≤ 1001` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 1001) : ∃ x, good n x = true := by
  by_cases c0 : n < 27
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 52
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 77
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 102
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 127
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 152
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 177
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 202
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 227
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 252
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 277
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 302
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 327
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 352
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 377
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 402
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 427
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 452
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 477
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 502
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 527
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 552
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 577
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 602
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 627
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 652
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 677
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 702
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 727
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 752
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 777
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 802
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 827
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 852
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 877
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 902
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 927
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 952
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 977
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.Aoeis_a230546Tab

open OMA.Aoeis_a230546Tab in
theorem OMA.solution : OMA.R_oeis_a230546_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
