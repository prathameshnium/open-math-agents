import OMAReductions.R_OeisA234246_conjecture_4_R1
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Step OeisA234246.conjecture_4.R1.H1: hypothesis H1 of reduction OeisA234246.conjecture_4.R1
-- Credit: @prathameshnium. Finite check for 61 ≤ n ≤ 460.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 0.

/-! Step OeisA234246.conjecture_4.R1.H1. -/

namespace OMA.AOeisA234246_conjecture_4Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `2` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 2 2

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
  have hnd := noDiv_sound p 2 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [k, s, r] => (decide (0 < k) && (decide (k < n) && (decide (∑ d ∈ Nat.divisors k, d = s) && decide (s + (n - k).totient = r * r))))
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
    ∃ k, 0 < k ∧ k < n ∧ IsSquare (σ 1 k + (n - k).totient) := by
  unfold core at h
  split at h
  next k s r =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3⟩ := h
    exact ⟨k, a0, a1, (by rw [ArithmeticFunction.sigma_one_apply, a2]; exact ⟨r, a3⟩)⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 61, …, 460`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[18, 39, 9], [6, 12, 6], [11, 12, 6], [3, 4, 8], [7, 8, 6], [1, 1, 7], [3, 4, 6], [43, 44, 8], [12, 28, 8], [15, 24, 8], [1, 1, 5], [9, 13, 7], [1, 1, 5], [62, 96, 10], [8, 15, 9], [6, 12, 6], [69, 96, 10], [6, 12, 6], [1, 1, 5], [3, 4, 8], [2, 3, 9], [31, 32, 8], [3, 4, 6], [6, 12, 6], [1, 1, 5]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 61 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[12, 28, 8], [41, 42, 8], [12, 28, 8], [11, 12, 6], [4, 7, 7], [1, 1, 5], [44, 84, 10], [10, 18, 10], [7, 8, 8], [6, 12, 10], [2, 3, 7], [15, 24, 8], [23, 24, 8], [3, 4, 6], [3, 4, 10], [11, 12, 6], [3, 4, 8], [12, 28, 10], [10, 18, 8], [1, 1, 7], [1, 1, 7], [12, 28, 10], [39, 56, 10], [43, 44, 8], [54, 120, 12]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 86 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[17, 18, 8], [6, 12, 8], [1, 1, 7], [14, 24, 8], [8, 15, 11], [18, 39, 9], [9, 13, 7], [9, 13, 11], [46, 72, 12], [12, 28, 8], [6, 12, 10], [3, 4, 10], [3, 4, 6], [1, 1, 9], [3, 4, 8], [11, 12, 10], [3, 4, 8], [34, 54, 10], [12, 28, 10], [33, 48, 12], [1, 1, 7], [35, 48, 12], [23, 24, 8], [21, 32, 12], [9, 13, 7]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 111 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[74, 114, 12], [10, 18, 12], [12, 28, 8], [32, 63, 13], [56, 120, 12], [1, 1, 7], [8, 15, 9], [28, 56, 12], [1, 1, 11], [1, 1, 7], [14, 24, 8], [12, 28, 10], [7, 8, 10], [18, 39, 13], [22, 36, 10], [27, 40, 10], [33, 48, 12], [24, 60, 12], [35, 48, 12], [16, 31, 13], [1, 1, 11], [1, 1, 7], [12, 28, 10], [41, 42, 10], [2, 3, 9]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 136 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[24, 60, 14], [49, 57, 13], [46, 72, 12], [12, 28, 10], [1, 1, 9], [1, 1, 9], [4, 7, 13], [43, 44, 12], [1, 1, 7], [15, 24, 12], [24, 60, 12], [11, 12, 12], [23, 24, 8], [24, 60, 10], [38, 60, 14], [1, 1, 11], [1, 1, 9], [9, 13, 13], [45, 78, 12], [9, 13, 11], [1, 1, 7], [22, 36, 10], [17, 18, 10], [1, 1, 11], [38, 60, 12]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 161 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[27, 40, 12], [14, 24, 14], [15, 24, 14], [3, 4, 8], [6, 12, 10], [54, 120, 16], [22, 36, 10], [22, 36, 12], [12, 28, 10], [7, 8, 10], [3, 4, 14], [3, 4, 10], [3, 4, 10], [51, 72, 12], [47, 48, 12], [1, 1, 9], [12, 28, 10], [51, 72, 12], [1, 1, 13], [83, 84, 12], [23, 24, 12], [6, 12, 12], [120, 360, 20], [22, 36, 14], [38, 60, 12]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 186 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[1, 1, 7], [11, 12, 12], [6, 12, 12], [22, 36, 10], [12, 28, 14], [1, 1, 13], [39, 56, 12], [11, 12, 12], [8, 15, 15], [24, 60, 12], [1, 1, 9], [8, 15, 11], [39, 56, 12], [3, 4, 14], [2, 3, 15], [1, 1, 11], [3, 4, 10], [12, 28, 10], [35, 48, 12], [35, 48, 12], [59, 60, 12], [1, 1, 11], [51, 72, 12], [12, 28, 10], [36, 91, 17]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 211 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[6, 12, 10], [55, 72, 12], [48, 124, 14], [14, 24, 12], [12, 28, 10], [3, 4, 10], [44, 84, 12], [35, 48, 12], [42, 96, 14], [1, 1, 11], [1, 1, 13], [1, 1, 9], [12, 28, 12], [1, 1, 11], [76, 140, 14], [37, 38, 12], [30, 72, 12], [21, 32, 12], [23, 24, 12], [47, 48, 12], [5, 6, 16], [12, 28, 14], [14, 24, 12], [15, 24, 12], [98, 171, 15]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 236 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[57, 80, 12], [1, 1, 13], [3, 4, 10], [10, 18, 12], [1, 1, 9], [105, 192, 18], [23, 24, 12], [46, 72, 12], [18, 39, 17], [21, 32, 14], [17, 18, 12], [58, 90, 14], [12, 28, 14], [6, 12, 12], [9, 13, 11], [44, 84, 14], [55, 72, 12], [86, 132, 14], [11, 12, 12], [18, 39, 13], [7, 8, 12], [6, 12, 10], [3, 4, 10], [81, 121, 17], [44, 84, 18]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 261 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[9, 13, 17], [1, 1, 11], [22, 36, 12], [7, 8, 10], [55, 72, 16], [3, 4, 10], [42, 96, 14], [33, 48, 12], [3, 4, 14], [35, 48, 12], [38, 60, 12], [28, 56, 18], [24, 60, 14], [71, 72, 12], [14, 24, 12], [1, 1, 9], [70, 144, 16], [20, 42, 18], [3, 4, 16], [34, 54, 18], [65, 84, 18], [36, 91, 19], [39, 56, 18], [1, 1, 11], [15, 24, 16]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 286 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[1, 1, 11], [28, 56, 14], [33, 48, 12], [21, 32, 18], [3, 4, 10], [46, 72, 12], [10, 18, 18], [23, 24, 16], [6, 12, 18], [94, 144, 16], [31, 32, 12], [14, 24, 12], [9, 13, 13], [1, 1, 17], [9, 13, 13], [81, 121, 17], [47, 48, 12], [6, 12, 12], [92, 168, 18], [4, 7, 13], [1, 1, 9], [38, 60, 12], [9, 13, 11], [44, 84, 14], [47, 48, 12]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 311 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[2, 3, 13], [38, 60, 18], [9, 13, 17], [3, 4, 10], [1, 1, 15], [27, 40, 14], [39, 56, 16], [27, 40, 14], [49, 57, 17], [1, 1, 13], [22, 36, 12], [9, 13, 13], [93, 128, 16], [19, 20, 10], [22, 36, 14], [1, 1, 11], [51, 72, 18], [21, 32, 14], [27, 40, 16], [8, 15, 19], [12, 28, 14], [133, 160, 16], [9, 13, 19], [24, 60, 18], [3, 4, 14]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 336 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[2, 3, 19], [33, 48, 18], [3, 4, 10], [14, 24, 12], [15, 24, 12], [1, 1, 17], [1, 1, 11], [10, 18, 14], [21, 32, 12], [31, 32, 16], [35, 48, 12], [29, 30, 18], [1, 1, 11], [22, 36, 14], [17, 18, 14], [47, 48, 18], [6, 12, 18], [27, 40, 16], [20, 42, 20], [14, 24, 12], [15, 24, 12], [6, 12, 14], [47, 48, 12], [3, 4, 16], [12, 28, 20]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 361 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[14, 24, 12], [5, 6, 14], [35, 48, 20], [3, 4, 14], [3, 4, 16], [3, 4, 14], [44, 84, 14], [1, 1, 13], [42, 96, 16], [6, 12, 20], [22, 36, 14], [1, 1, 11], [43, 44, 18], [50, 93, 21], [3, 4, 20], [6, 12, 18], [57, 80, 16], [28, 56, 16], [1, 1, 19], [77, 96, 16], [11, 12, 18], [1, 1, 13], [1, 1, 19], [54, 120, 20], [14, 24, 12]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 386 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[15, 24, 12], [85, 108, 18], [11, 12, 12], [39, 56, 16], [100, 217, 19], [42, 96, 16], [30, 72, 18], [12, 28, 14], [3, 4, 14], [6, 12, 12], [69, 96, 16], [9, 13, 19], [3, 4, 10], [33, 48, 20], [11, 12, 12], [9, 13, 17], [46, 72, 18], [1, 1, 19], [3, 4, 12], [8, 15, 15], [1, 1, 13], [9, 13, 17], [46, 72, 18], [27, 40, 20], [79, 80, 16]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 411 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[1, 1, 15], [9, 13, 15], [47, 48, 20], [86, 132, 22], [3, 4, 20], [2, 3, 21], [12, 28, 14], [39, 56, 16], [3, 4, 16], [3, 4, 14], [189, 320, 24], [71, 72, 16], [2, 3, 15], [145, 180, 18], [33, 48, 18], [1, 1, 11], [35, 48, 18], [1, 1, 15], [27, 40, 20], [35, 48, 12], [1, 1, 17], [33, 48, 16], [35, 48, 18], [12, 28, 18], [1, 1, 17]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 436 w15 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `61 ≤ n ≤ 460` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 61 ≤ n) (h2 : n ≤ 460) : ∃ x, good n x = true := by
  by_cases c0 : n < 86
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 111
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 136
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 161
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 186
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 211
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 236
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 261
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 286
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 311
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 336
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 361
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 386
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 411
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 436
  · exact chunk ok14 len14 (by omega) (by omega)
  exact chunk ok15 len15 (by omega) (by omega)

end OMA.AOeisA234246_conjecture_4Tab

open OMA.AOeisA234246_conjecture_4Tab in
theorem OMA.solution : OMA.R_OeisA234246_conjecture_4_R1.H1 := by
  intro n hn hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
