import OMAReductions.R_OeisA233544_conjecture_3_R1
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Step OeisA233544.conjecture_3.R1.H1: hypothesis H1 of reduction OeisA233544.conjecture_3.R1
-- Credit: @prathameshnium. Finite check for 2 ≤ n ≤ 401.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 8209.

/-! Step OeisA233544.conjecture_3.R1.H1. -/

namespace OMA.AOeisA233544_conjecture_3Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `92` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 92 2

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
  have hnd := noDiv_sound p 92 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [k, m, s] => (decide (0 < k) && (decide (0 < m) && (decide (n = k + m) && (decide (∑ d ∈ Nat.divisors k, d = s) && isPrimeB (s + m.totient ^ 2)))))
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k + m.totient ^ 2) := by
  unfold core at h
  split at h
  next k m s =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    exact ⟨k, m, a0, a1, a2, (by rw [ArithmeticFunction.sigma_one_apply, a3]; exact isPrimeB_sound _ a4)⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 2, …, 401`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[1, 1, 1], [1, 2, 1], [1, 3, 1], [1, 4, 1], [2, 4, 3], [1, 6, 1], [2, 6, 3], [1, 8, 1], [4, 6, 7], [1, 10, 1], [11, 1, 12], [11, 2, 12], [2, 12, 3], [9, 6, 13], [4, 12, 7], [9, 8, 13], [17, 1, 18], [17, 2, 18], [8, 12, 15], [9, 12, 13], [4, 18, 7], [22, 1, 36], [22, 2, 36], [24, 1, 60], [16, 10, 31]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 2 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[26, 1, 42], [27, 1, 40], [27, 2, 40], [29, 1, 30], [29, 2, 30], [2, 30, 3], [25, 8, 31], [16, 18, 31], [25, 10, 31], [32, 4, 63], [25, 12, 31], [32, 6, 63], [38, 1, 60], [38, 2, 60], [36, 5, 91], [41, 1, 42], [41, 2, 42], [32, 12, 63], [36, 9, 91], [45, 1, 78], [46, 1, 72], [46, 2, 72], [1, 48, 1], [36, 14, 91], [9, 42, 13]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 27 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[49, 3, 57], [49, 4, 57], [49, 5, 57], [49, 6, 57], [55, 1, 72], [49, 8, 57], [50, 8, 93], [49, 10, 57], [59, 1, 60], [59, 2, 60], [50, 12, 93], [62, 1, 96], [62, 2, 96], [50, 15, 93], [50, 16, 93], [64, 3, 127], [64, 4, 127], [68, 1, 126], [69, 1, 96], [69, 2, 96], [71, 1, 72], [71, 2, 72], [50, 24, 93], [72, 3, 195], [72, 4, 195]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 52 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[72, 5, 195], [77, 1, 96], [77, 2, 96], [50, 30, 93], [49, 32, 57], [64, 18, 127], [82, 1, 126], [82, 2, 126], [64, 21, 127], [85, 1, 108], [85, 2, 108], [81, 7, 121], [81, 8, 121], [81, 9, 121], [81, 10, 121], [91, 1, 112], [91, 2, 112], [64, 30, 127], [81, 14, 121], [36, 60, 91], [49, 48, 57], [50, 48, 93], [81, 18, 121], [99, 1, 156], [99, 2, 156]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 77 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[101, 1, 102], [101, 2, 102], [64, 40, 127], [104, 1, 210], [105, 1, 192], [106, 1, 162], [107, 1, 108], [107, 2, 108], [100, 10, 217], [100, 11, 217], [100, 12, 217], [36, 77, 91], [81, 33, 121], [114, 1, 240], [114, 2, 240], [116, 1, 210], [116, 2, 210], [118, 1, 180], [118, 2, 180], [64, 57, 127], [100, 22, 217], [98, 25, 171], [121, 3, 133], [121, 4, 133], [121, 5, 133]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 102 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[121, 6, 133], [126, 2, 312], [121, 8, 133], [100, 30, 217], [121, 10, 133], [121, 11, 133], [121, 12, 133], [121, 13, 133], [36, 99, 91], [121, 15, 133], [121, 16, 133], [137, 1, 138], [137, 2, 138], [128, 12, 255], [121, 20, 133], [141, 1, 192], [141, 2, 192], [100, 44, 217], [121, 24, 133], [145, 1, 180], [145, 2, 180], [146, 2, 222], [147, 2, 228], [149, 1, 150], [149, 2, 150]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 127 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[150, 2, 372], [121, 32, 133], [144, 10, 403], [121, 34, 133], [155, 1, 192], [155, 2, 192], [144, 14, 403], [158, 1, 240], [158, 2, 240], [160, 1, 378], [161, 1, 192], [161, 2, 192], [144, 20, 403], [162, 3, 363], [162, 4, 363], [162, 5, 363], [162, 6, 363], [121, 48, 133], [162, 8, 363], [144, 27, 403], [162, 10, 363], [162, 11, 363], [169, 5, 183], [121, 54, 133], [144, 32, 403]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 152 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[169, 8, 183], [177, 1, 240], [169, 10, 183], [179, 1, 180], [179, 2, 180], [180, 2, 546], [182, 1, 336], [182, 2, 336], [144, 41, 403], [185, 1, 228], [185, 2, 228], [50, 138, 93], [188, 1, 336], [188, 2, 336], [169, 22, 183], [191, 1, 192], [191, 2, 192], [192, 2, 508], [144, 51, 403], [195, 1, 336], [195, 2, 336], [197, 1, 198], [197, 2, 198], [50, 150, 93], [169, 32, 183]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 177 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[162, 40, 363], [202, 1, 306], [203, 1, 240], [203, 2, 240], [144, 62, 403], [206, 1, 312], [206, 2, 312], [207, 2, 312], [209, 1, 240], [209, 2, 240], [196, 16, 399], [212, 1, 378], [212, 2, 378], [162, 53, 363], [196, 20, 399], [169, 48, 183], [217, 1, 256], [217, 2, 256], [218, 2, 330], [121, 100, 133], [162, 60, 363], [222, 1, 456], [222, 2, 456], [121, 104, 133], [196, 30, 399]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 202 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[169, 58, 183], [227, 1, 228], [227, 2, 228], [225, 5, 403], [230, 1, 432], [230, 2, 432], [225, 8, 403], [225, 9, 403], [225, 10, 403], [225, 11, 403], [225, 12, 403], [236, 2, 420], [238, 1, 432], [239, 1, 240], [239, 2, 240], [225, 17, 403], [225, 18, 403], [225, 19, 403], [225, 20, 403], [225, 21, 403], [225, 22, 403], [247, 1, 280], [247, 2, 280], [249, 1, 336], [249, 2, 336]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 227 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[225, 27, 403], [242, 11, 399], [225, 29, 403], [225, 30, 403], [255, 1, 432], [255, 2, 432], [242, 16, 399], [225, 34, 403], [196, 64, 399], [225, 36, 403], [242, 20, 399], [262, 1, 396], [262, 2, 396], [256, 9, 511], [242, 24, 399], [225, 42, 403], [200, 68, 465], [169, 100, 183], [269, 1, 270], [269, 2, 270], [242, 30, 399], [225, 48, 403], [273, 1, 448], [273, 2, 448], [275, 1, 372]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 252 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[275, 2, 372], [276, 2, 672], [278, 1, 420], [278, 2, 420], [256, 25, 511], [281, 1, 282], [281, 2, 282], [282, 2, 576], [225, 60, 403], [225, 61, 403], [225, 62, 403], [287, 1, 336], [287, 2, 336], [225, 65, 403], [290, 1, 540], [289, 3, 307], [289, 4, 307], [288, 6, 819], [289, 6, 307], [200, 96, 465], [296, 1, 570], [296, 2, 570], [288, 11, 819], [299, 1, 336], [299, 2, 336]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 277 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[301, 1, 352], [301, 2, 352], [303, 1, 408], [303, 2, 408], [305, 1, 372], [305, 2, 372], [289, 19, 307], [308, 1, 672], [308, 2, 672], [310, 1, 576], [311, 1, 312], [311, 2, 312], [225, 89, 403], [200, 115, 465], [289, 27, 307], [242, 75, 399], [288, 30, 819], [169, 150, 183], [200, 120, 465], [289, 32, 307], [321, 1, 432], [321, 2, 432], [322, 2, 576], [225, 100, 403], [256, 70, 511]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 302 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[289, 38, 307], [289, 39, 307], [289, 40, 307], [328, 2, 630], [324, 7, 847], [324, 8, 847], [324, 9, 847], [324, 10, 847], [324, 11, 847], [335, 1, 408], [335, 2, 408], [324, 14, 847], [324, 15, 847], [339, 1, 456], [339, 2, 456], [340, 2, 756], [289, 54, 307], [343, 1, 400], [343, 2, 400], [345, 1, 576], [346, 1, 522], [347, 1, 348], [347, 2, 348], [324, 26, 847], [324, 27, 847]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 327 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[324, 28, 847], [338, 15, 549], [338, 16, 549], [324, 31, 847], [355, 1, 432], [355, 2, 432], [357, 1, 576], [358, 1, 540], [358, 2, 540], [289, 72, 307], [338, 24, 549], [362, 1, 546], [362, 2, 546], [324, 41, 847], [361, 5, 381], [289, 78, 307], [338, 30, 549], [361, 8, 381], [369, 1, 546], [361, 10, 381], [371, 1, 432], [361, 12, 381], [242, 132, 399], [324, 51, 847], [324, 52, 847]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 352 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[289, 88, 307], [377, 1, 420], [377, 2, 420], [324, 56, 847], [324, 57, 847], [289, 93, 307], [382, 1, 576], [382, 2, 576], [384, 1, 1020], [385, 1, 576], [385, 2, 576], [324, 64, 847], [289, 100, 307], [144, 246, 403], [390, 1, 1008], [391, 1, 432], [391, 2, 432], [324, 70, 847], [392, 3, 855], [392, 4, 855], [396, 1, 1092], [392, 6, 855], [398, 1, 600], [398, 2, 600], [399, 2, 640]]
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

end OMA.AOeisA233544_conjecture_3Tab

open OMA.AOeisA233544_conjecture_3Tab in
theorem OMA.solution : OMA.R_OeisA233544_conjecture_3_R1.H1 := by
  intro n hn hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
