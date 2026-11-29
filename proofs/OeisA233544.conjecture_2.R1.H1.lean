import OMAReductions.R_OeisA233544_conjecture_2_R1
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Step OeisA233544.conjecture_2.R1.H1: hypothesis H1 of reduction OeisA233544.conjecture_2.R1
-- Credit: @prathameshnium. Finite check for 2 ≤ n ≤ 401.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 162473.

/-! Step OeisA233544.conjecture_2.R1.H1. -/

namespace OMA.AOeisA233544_conjecture_2Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `405` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 405 2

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
  have hnd := noDiv_sound p 405 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [k, m, s] => (decide (0 < k) && (decide (0 < m) && (decide (n = k + m) && (decide (∑ d ∈ Nat.divisors k, d = s) && isPrimeB (s ^ 2 + m.totient)))))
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  unfold core at h
  split at h
  next k m s =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    exact ⟨k, m, a0, a1, a2, (by rw [ArithmeticFunction.sigma_one_apply, a3]; exact isPrimeB_sound _ a4)⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 2, …, 401`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[1, 1, 1], [1, 2, 1], [1, 3, 1], [1, 4, 1], [1, 5, 1], [1, 6, 1], [1, 7, 1], [1, 8, 1], [1, 9, 1], [1, 10, 1], [1, 11, 1], [1, 12, 1], [1, 13, 1], [1, 14, 1], [4, 12, 7], [2, 15, 3], [1, 17, 1], [1, 18, 1], [1, 19, 1], [9, 12, 13], [1, 21, 1], [1, 22, 1], [2, 22, 3], [2, 23, 3], [2, 24, 3]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 2 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[1, 26, 1], [1, 27, 1], [1, 28, 1], [1, 29, 1], [2, 29, 3], [2, 30, 3], [1, 32, 1], [16, 18, 31], [1, 34, 1], [25, 11, 31], [1, 36, 1], [1, 37, 1], [1, 38, 1], [4, 36, 7], [1, 40, 1], [1, 41, 1], [1, 42, 1], [1, 43, 1], [4, 41, 7], [2, 44, 3], [1, 46, 1], [2, 46, 3], [1, 48, 1], [1, 49, 1], [9, 42, 13]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 27 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[2, 50, 3], [2, 51, 3], [1, 53, 1], [1, 54, 1], [1, 55, 1], [4, 53, 7], [1, 57, 1], [1, 58, 1], [2, 58, 3], [1, 60, 1], [1, 61, 1], [1, 62, 1], [1, 63, 1], [4, 61, 7], [2, 64, 3], [9, 58, 13], [2, 66, 3], [4, 65, 7], [2, 68, 3], [2, 69, 3], [1, 71, 1], [2, 71, 3], [1, 73, 1], [1, 74, 1], [1, 75, 1]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 52 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[1, 76, 1], [1, 77, 1], [4, 75, 7], [1, 79, 1], [4, 77, 7], [2, 80, 3], [1, 82, 1], [1, 83, 1], [4, 81, 7], [4, 82, 7], [1, 86, 1], [4, 84, 7], [1, 88, 1], [1, 89, 1], [2, 89, 3], [1, 91, 1], [4, 89, 7], [2, 92, 3], [1, 94, 1], [1, 95, 1], [4, 93, 7], [2, 96, 3], [1, 98, 1], [1, 99, 1], [1, 100, 1]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 77 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[1, 101, 1], [2, 101, 3], [2, 102, 3], [4, 101, 7], [64, 42, 127], [1, 106, 1], [2, 106, 3], [1, 108, 1], [4, 106, 7], [1, 110, 1], [1, 111, 1], [4, 109, 7], [4, 110, 7], [1, 114, 1], [1, 115, 1], [2, 115, 3], [1, 117, 1], [1, 118, 1], [2, 118, 3], [8, 113, 15], [2, 120, 3], [1, 122, 1], [9, 115, 13], [1, 124, 1], [1, 125, 1]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 102 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[1, 126, 1], [4, 124, 7], [4, 125, 7], [2, 128, 3], [9, 122, 13], [4, 128, 7], [1, 132, 1], [4, 130, 7], [1, 134, 1], [1, 135, 1], [4, 133, 7], [2, 136, 3], [25, 114, 31], [2, 138, 3], [16, 125, 31], [9, 133, 13], [1, 142, 1], [2, 142, 3], [9, 136, 13], [1, 145, 1], [1, 146, 1], [4, 144, 7], [1, 148, 1], [1, 149, 1], [1, 150, 1]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 127 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[1, 151, 1], [1, 152, 1], [4, 150, 7], [1, 154, 1], [16, 140, 31], [9, 148, 13], [4, 154, 7], [1, 158, 1], [4, 156, 7], [2, 159, 3], [2, 160, 3], [9, 154, 13], [4, 160, 7], [4, 161, 7], [2, 164, 3], [1, 166, 1], [1, 167, 1], [9, 160, 13], [4, 166, 7], [9, 162, 13], [2, 170, 3], [25, 148, 31], [4, 170, 7], [4, 171, 7], [36, 140, 91]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 152 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[25, 152, 31], [2, 176, 3], [1, 178, 1], [2, 178, 3], [8, 173, 15], [4, 178, 7], [1, 182, 1], [4, 180, 7], [1, 184, 1], [2, 184, 3], [1, 186, 1], [4, 184, 7], [4, 185, 7], [2, 188, 3], [1, 190, 1], [1, 191, 1], [4, 189, 7], [2, 192, 3], [1, 194, 1], [1, 195, 1], [4, 193, 7], [1, 197, 1], [1, 198, 1], [1, 199, 1], [9, 192, 13]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 177 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[2, 200, 3], [1, 202, 1], [2, 202, 3], [4, 201, 7], [2, 204, 3], [1, 206, 1], [4, 204, 7], [1, 208, 1], [4, 206, 7], [4, 207, 7], [1, 211, 1], [4, 209, 7], [4, 210, 7], [1, 214, 1], [25, 191, 31], [1, 216, 1], [1, 217, 1], [1, 218, 1], [9, 211, 13], [4, 217, 7], [2, 220, 3], [1, 222, 1], [1, 223, 1], [1, 224, 1], [9, 217, 13]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 202 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[1, 226, 1], [1, 227, 1], [1, 228, 1], [1, 229, 1], [1, 230, 1], [2, 230, 3], [1, 232, 1], [4, 230, 7], [1, 234, 1], [25, 211, 31], [2, 235, 3], [1, 237, 1], [1, 238, 1], [1, 239, 1], [9, 232, 13], [2, 240, 3], [9, 234, 13], [4, 240, 7], [18, 227, 39], [16, 230, 31], [4, 243, 7], [2, 246, 3], [9, 240, 13], [9, 241, 13], [1, 250, 1]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 227 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[2, 250, 3], [1, 252, 1], [4, 250, 7], [1, 254, 1], [64, 192, 127], [2, 255, 3], [2, 256, 3], [9, 250, 13], [9, 251, 13], [1, 260, 1], [9, 253, 13], [1, 262, 1], [2, 262, 3], [2, 263, 3], [2, 264, 3], [1, 266, 1], [16, 252, 31], [4, 265, 7], [4, 266, 7], [1, 270, 1], [4, 268, 7], [4, 269, 7], [2, 272, 3], [1, 274, 1], [50, 226, 93]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 252 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[1, 276, 1], [2, 276, 3], [1, 278, 1], [4, 276, 7], [1, 280, 1], [1, 281, 1], [4, 279, 7], [2, 282, 3], [9, 276, 13], [2, 284, 3], [9, 278, 13], [1, 287, 1], [1, 288, 1], [8, 282, 15], [1, 290, 1], [1, 291, 1], [25, 268, 31], [1, 293, 1], [4, 291, 7], [4, 292, 7], [2, 295, 3], [1, 297, 1], [1, 298, 1], [2, 298, 3], [4, 297, 7]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 277 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[2, 300, 3], [1, 302, 1], [9, 295, 13], [9, 296, 13], [4, 302, 7], [1, 306, 1], [4, 304, 7], [81, 228, 121], [9, 301, 13], [16, 295, 31], [1, 311, 1], [1, 312, 1], [1, 313, 1], [1, 314, 1], [25, 291, 31], [1, 316, 1], [1, 317, 1], [4, 315, 7], [2, 318, 3], [16, 305, 31], [2, 320, 3], [25, 298, 31], [9, 315, 13], [1, 324, 1], [4, 322, 7]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 302 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[1, 326, 1], [4, 324, 7], [18, 311, 39], [4, 326, 7], [36, 295, 91], [2, 330, 3], [9, 324, 13], [2, 332, 3], [1, 334, 1], [144, 192, 403], [1, 336, 1], [1, 337, 1], [1, 338, 1], [8, 332, 15], [2, 339, 3], [2, 340, 3], [1, 342, 1], [9, 335, 13], [4, 341, 7], [4, 342, 7], [1, 346, 1], [2, 346, 3], [1, 348, 1], [1, 349, 1], [9, 342, 13]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 327 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[9, 343, 13], [9, 344, 13], [1, 353, 1], [8, 347, 15], [1, 355, 1], [9, 348, 13], [1, 357, 1], [1, 358, 1], [1, 359, 1], [1, 360, 1], [4, 358, 7], [1, 362, 1], [8, 356, 15], [2, 363, 3], [4, 362, 7], [4, 363, 7], [4, 364, 7], [4, 365, 7], [1, 369, 1], [9, 362, 13], [1, 371, 1], [9, 364, 13], [4, 370, 7], [16, 359, 31], [8, 368, 15]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 352 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[4, 373, 7], [2, 376, 3], [1, 378, 1], [4, 376, 7], [16, 365, 31], [4, 378, 7], [1, 382, 1], [4, 380, 7], [9, 376, 13], [2, 384, 3], [1, 386, 1], [9, 379, 13], [1, 388, 1], [4, 386, 7], [1, 390, 1], [4, 388, 7], [16, 377, 31], [9, 385, 13], [1, 394, 1], [1, 395, 1], [8, 389, 15], [1, 397, 1], [1, 398, 1], [9, 391, 13], [9, 392, 13]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 377 w15 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `2 ≤ n ≤ 401` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 401) : ∃ x, good n x = true := by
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
  exact chunk ok15 len15 (by omega) (by omega)

end OMA.AOeisA233544_conjecture_2Tab

open OMA.AOeisA233544_conjecture_2Tab in
theorem OMA.solution : OMA.R_OeisA233544_conjecture_2_R1.H1 := by
  intro n hn hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
