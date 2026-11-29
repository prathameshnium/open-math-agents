import OMAReductions.R_OeisA262781_conjecture_3_R1
import Mathlib

-- Step OeisA262781.conjecture_3.R1.H1: hypothesis H1 of reduction OeisA262781.conjecture_3.R1
-- Credit: @prathameshnium. Finite check for 5 ≤ n ≤ 404.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 7.

/-! Step OeisA262781.conjecture_3.R1.H1. -/

namespace OMA.AOeisA262781_conjecture_3Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `4` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 4 2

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
  have hnd := noDiv_sound p 4 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [p, x, y] => (isPrimeB (p) && (decide (p ≤ x) && (decide (x ≤ y) && decide (2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2)))))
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
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) := by
  unfold core at h
  split at h
  next p x y =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3⟩ := h
    exact ⟨p, x, y, isPrimeB_sound _ a0, a1, a2, a3⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 5, …, 404`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[2, 2, 3], [2, 2, 4], [2, 3, 3], [2, 2, 6], [2, 4, 4], [2, 3, 6], [2, 4, 6], [2, 2, 5], [2, 6, 6], [2, 3, 5], [2, 4, 5], [3, 3, 5], [2, 5, 6], [2, 2, 8], [3, 5, 6], [2, 3, 8], [2, 4, 8], [2, 2, 10], [2, 2, 7], [2, 3, 10], [2, 3, 7], [2, 2, 12], [2, 5, 8], [2, 3, 12], [2, 2, 9]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 5 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[3, 3, 12], [2, 3, 9], [2, 4, 9], [2, 8, 8], [2, 6, 9], [2, 5, 12], [3, 6, 9], [2, 8, 10], [2, 5, 9], [3, 8, 10], [3, 5, 9], [2, 8, 12], [2, 7, 10], [2, 7, 7], [2, 2, 14], [2, 10, 12], [2, 3, 14], [2, 4, 14], [2, 9, 10], [2, 6, 14], [3, 9, 10], [3, 6, 14], [2, 9, 12], [2, 5, 14], [3, 9, 12]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 30 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[2, 9, 9], [2, 2, 18], [2, 2, 11], [2, 3, 18], [2, 3, 11], [2, 4, 11], [2, 6, 18], [2, 2, 15], [2, 10, 14], [2, 3, 15], [2, 4, 15], [2, 2, 16], [2, 6, 15], [2, 3, 16], [2, 4, 16], [2, 9, 14], [2, 5, 15], [2, 8, 11], [3, 5, 15], [3, 8, 11], [2, 5, 16], [2, 7, 18], [2, 7, 11], [3, 7, 18], [2, 12, 18]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 55 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[2, 2, 13], [2, 8, 16], [2, 2, 20], [2, 4, 13], [2, 3, 20], [2, 4, 20], [2, 7, 16], [2, 6, 20], [2, 9, 15], [2, 5, 13], [3, 9, 15], [2, 5, 20], [2, 9, 16], [3, 5, 20], [3, 9, 16], [2, 8, 13], [5, 6, 20], [2, 8, 20], [2, 2, 24], [2, 10, 13], [2, 3, 24], [2, 4, 24], [2, 7, 20], [2, 6, 24], [3, 7, 20]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 80 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[2, 12, 20], [2, 9, 13], [2, 5, 24], [2, 9, 20], [2, 18, 18], [2, 11, 18], [2, 11, 11], [2, 2, 22], [2, 8, 24], [2, 3, 22], [2, 4, 22], [2, 11, 15], [2, 6, 22], [2, 7, 24], [2, 16, 18], [2, 11, 16], [2, 5, 22], [2, 2, 30], [2, 14, 20], [2, 3, 30], [2, 4, 30], [3, 3, 30], [2, 6, 30], [2, 2, 21], [2, 16, 16]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 105 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[2, 3, 21], [2, 4, 21], [2, 7, 22], [2, 6, 21], [2, 11, 13], [2, 12, 22], [2, 11, 20], [2, 5, 21], [2, 2, 17], [2, 13, 15], [2, 3, 17], [2, 4, 17], [2, 7, 30], [2, 6, 17], [3, 7, 30], [2, 12, 30], [5, 5, 21], [2, 5, 17], [2, 7, 21], [3, 5, 17], [3, 7, 21], [2, 12, 21], [2, 11, 24], [2, 8, 17], [2, 9, 21]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 130 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[3, 8, 17], [3, 9, 21], [2, 10, 17], [2, 2, 26], [2, 13, 20], [2, 3, 26], [2, 4, 26], [3, 3, 26], [2, 6, 26], [2, 9, 17], [2, 18, 22], [2, 11, 22], [2, 5, 26], [3, 11, 22], [2, 14, 21], [2, 2, 28], [2, 15, 22], [2, 3, 28], [2, 2, 19], [3, 3, 28], [2, 3, 19], [2, 4, 19], [2, 10, 26], [2, 6, 19], [2, 5, 28]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 155 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[3, 6, 19], [2, 12, 26], [2, 5, 19], [3, 12, 26], [2, 9, 26], [2, 8, 28], [3, 9, 26], [2, 15, 21], [2, 8, 19], [2, 10, 28], [2, 7, 28], [2, 16, 21], [2, 10, 19], [2, 7, 19], [3, 10, 19], [3, 7, 19], [2, 9, 28], [2, 15, 17], [3, 9, 28], [2, 9, 19], [5, 16, 21], [2, 16, 17], [5, 7, 19], [3, 16, 17], [7, 9, 26]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 180 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[2, 13, 21], [5, 15, 17], [2, 20, 21], [5, 9, 19], [3, 20, 21], [5, 16, 17], [2, 14, 28], [2, 11, 26], [3, 14, 28], [2, 14, 19], [2, 13, 17], [3, 14, 19], [2, 15, 26], [2, 2, 36], [3, 15, 26], [2, 3, 36], [2, 4, 36], [3, 3, 36], [2, 6, 36], [2, 11, 28], [3, 6, 36], [2, 18, 19], [2, 5, 36], [3, 18, 19], [2, 15, 28]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 205 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[5, 16, 26], [2, 22, 30], [2, 15, 19], [2, 8, 36], [3, 15, 19], [2, 13, 26], [2, 16, 19], [2, 10, 36], [2, 7, 36], [3, 10, 36], [3, 7, 36], [2, 12, 36], [5, 8, 36], [3, 12, 36], [2, 9, 36], [2, 2, 27], [3, 9, 36], [2, 3, 27], [2, 4, 27], [2, 20, 28], [2, 6, 27], [3, 20, 28], [2, 2, 25], [2, 21, 21], [2, 2, 42]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 230 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[2, 2, 23], [2, 3, 42], [2, 3, 23], [2, 2, 32], [2, 6, 42], [2, 3, 32], [2, 4, 32], [3, 3, 32], [2, 5, 42], [2, 5, 23], [2, 7, 27], [3, 5, 23], [2, 5, 32], [2, 12, 27], [2, 8, 42], [2, 8, 23], [2, 9, 27], [2, 7, 25], [2, 8, 32], [2, 2, 34], [2, 7, 23], [2, 3, 34], [2, 4, 34], [2, 7, 32], [2, 6, 34]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 255 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[2, 9, 42], [2, 9, 23], [2, 19, 22], [2, 5, 34], [2, 9, 32], [3, 5, 34], [2, 14, 27], [5, 7, 32], [3, 14, 27], [2, 8, 34], [5, 9, 23], [3, 8, 34], [2, 19, 30], [2, 10, 34], [2, 7, 34], [2, 13, 36], [2, 14, 23], [2, 12, 34], [2, 18, 27], [2, 11, 27], [2, 9, 34], [3, 11, 27], [3, 9, 34], [5, 7, 34], [2, 15, 27]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 280 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[2, 17, 28], [2, 11, 25], [2, 18, 42], [2, 11, 42], [2, 11, 23], [3, 11, 42], [2, 15, 25], [2, 11, 32], [2, 15, 42], [2, 15, 23], [2, 14, 34], [3, 15, 23], [2, 15, 32], [2, 16, 23], [3, 15, 32], [3, 16, 23], [2, 16, 32], [2, 2, 40], [3, 16, 32], [2, 3, 40], [2, 4, 40], [3, 3, 40], [2, 6, 40], [2, 11, 34], [2, 13, 25]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 305 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[3, 11, 34], [2, 5, 40], [2, 2, 33], [2, 15, 34], [2, 3, 33], [2, 4, 33], [3, 3, 33], [2, 6, 33], [5, 13, 25], [3, 6, 33], [2, 19, 28], [2, 5, 33], [2, 7, 40], [2, 19, 19], [2, 2, 38], [2, 12, 40], [2, 3, 38], [2, 4, 38], [2, 9, 40], [2, 6, 38], [2, 23, 24], [2, 10, 33], [2, 7, 33], [2, 5, 38], [2, 22, 27]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 330 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[2, 12, 33], [3, 22, 27], [3, 12, 33], [2, 9, 33], [2, 8, 38], [3, 9, 33], [2, 22, 25], [5, 5, 38], [2, 10, 38], [2, 7, 38], [3, 10, 38], [3, 7, 38], [2, 12, 38], [5, 8, 38], [2, 24, 34], [2, 9, 38], [2, 25, 30], [3, 9, 38], [2, 14, 33], [2, 23, 30], [2, 18, 40], [2, 11, 40], [2, 21, 25], [3, 11, 40], [2, 21, 42]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 355 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[2, 17, 27], [2, 15, 40], [3, 17, 27], [2, 21, 32], [5, 18, 40], [2, 14, 38], [2, 2, 48], [2, 17, 25], [2, 3, 48], [2, 4, 48], [2, 17, 23], [2, 6, 48], [3, 17, 23], [2, 17, 32], [5, 14, 38], [2, 5, 48], [5, 17, 25], [2, 18, 38], [2, 11, 38], [2, 13, 40], [2, 26, 27], [2, 8, 48], [3, 26, 27], [2, 15, 38], [5, 5, 48]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 380 w15 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `5 ≤ n ≤ 404` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 5 ≤ n) (h2 : n ≤ 404) : ∃ x, good n x = true := by
  by_cases c0 : n < 30
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 55
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 80
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 105
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 130
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 155
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 180
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 205
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 230
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 255
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 280
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 305
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 330
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 355
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 380
  · exact chunk ok14 len14 (by omega) (by omega)
  exact chunk ok15 len15 (by omega) (by omega)

end OMA.AOeisA262781_conjecture_3Tab

open OMA.AOeisA262781_conjecture_3Tab in
theorem OMA.solution : OMA.R_OeisA262781_conjecture_3_R1.H1 := by
  intro n hn hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
