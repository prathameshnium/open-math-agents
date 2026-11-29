import OMAReductions.R_Lemoine_lemoine_conjecture_extension_R1
import Mathlib

-- Step Lemoine.lemoine_conjecture_extension.R1.H1: hypothesis H1 of reduction Lemoine.lemoine_conjecture_extension.R1
-- Credit: @prathameshnium. Finite check for 9 ≤ n ≤ 1008.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 15173.

/-! Step Lemoine.lemoine_conjecture_extension.R1.H1. -/

namespace OMA.ALemoine_lemoine_conjecture_extensionTab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `125` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 125 2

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
  have hnd := noDiv_sound p 125 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [p, q, r, s, a, b] => (decide (p ≠ 2) && (isPrimeB (p) && (decide (q ≠ 2) && (isPrimeB (q) && (decide (r ≠ 2) && (isPrimeB (r) && (decide (s ≠ 2) && (isPrimeB (s) && (decide (p + 2 * q = n) && (decide (2 + p * q = 2 ^ a + r) && decide (2 * p + q = 2 ^ b + s)))))))))))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := (!(decide (Odd n)) || core n w)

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
    ∃ (p q r s a b : ℕ), Lemoine.OddPrime p ∧ Lemoine.OddPrime q ∧ Lemoine.OddPrime r ∧ Lemoine.OddPrime s ∧
    p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s := by
  unfold core at h
  split at h
  next p q r s a b =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
    exact ⟨p, q, r, s, a, b, (by unfold Lemoine.OddPrime; exact ⟨a0, isPrimeB_sound _ a1⟩), (by unfold Lemoine.OddPrime; exact ⟨a2, isPrimeB_sound _ a3⟩), (by unfold Lemoine.OddPrime; exact ⟨a4, isPrimeB_sound _ a5⟩), (by unfold Lemoine.OddPrime; exact ⟨a6, isPrimeB_sound _ a7⟩), a8, a9, a10⟩
  next => exact absurd h Bool.false_ne_true

theorem good_sound (n : ℕ) (w : List ℕ) (hn : 8 < n) (odd : Odd n)
    (h : good n w = true) : ∃ (p q r s a b : ℕ), Lemoine.OddPrime p ∧ Lemoine.OddPrime q ∧ Lemoine.OddPrime r ∧ Lemoine.OddPrime s ∧
    p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s := by
  simp only [good, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd odd (by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using h)
  · exact core_sound n w h

/-! One witness for each `n = 9, …, 1008`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[3, 3, 3, 5, 3, 2], [], [5, 3, 13, 5, 2, 3], [], [7, 3, 7, 13, 4, 2], [], [5, 5, 11, 7, 4, 3], [], [7, 5, 5, 3, 5, 4], [], [5, 7, 5, 13, 5, 2], [], [7, 7, 19, 5, 5, 4], [], [13, 5, 3, 23, 6, 3], [], [3, 11, 3, 13, 5, 2], [], [17, 5, 23, 7, 6, 5], [], [23, 3, 7, 17, 6, 5], [], [5, 13, 3, 7, 6, 4], [], [19, 7, 7, 13, 7, 5]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 9 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[], [13, 11, 17, 5, 7, 5], [], [11, 13, 17, 3, 7, 5], [], [5, 17, 23, 11, 6, 4], [], [31, 5, 29, 3, 7, 6], [], [5, 19, 89, 13, 3, 4], [], [7, 19, 7, 17, 7, 4], [], [37, 5, 59, 47, 7, 5], [], [3, 23, 7, 13, 6, 4], [], [37, 7, 5, 17, 8, 6], [], [47, 3, 79, 89, 6, 3], [], [17, 19, 197, 37, 7, 4], [], [43, 7, 47, 29, 8, 6], []]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 34 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[53, 3, 97, 101, 6, 3], [], [3, 29, 73, 3, 4, 5], [], [5, 29, 19, 7, 7, 5], [], [3, 31, 31, 5, 6, 5], [], [5, 31, 29, 37, 7, 2], [], [23, 23, 19, 5, 9, 6], [], [13, 29, 251, 23, 7, 5], [], [47, 13, 101, 43, 9, 6], [], [53, 11, 73, 53, 9, 6], [], [19, 29, 41, 3, 9, 6], [], [5, 37, 59, 31, 7, 4], [], [7, 37, 5, 19, 8, 5], [], [73, 5, 239, 23, 7, 7]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 59 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[], [3, 41, 61, 31, 6, 4], [], [5, 41, 79, 19, 7, 5], [], [3, 43, 3, 17, 7, 5], [], [5, 43, 89, 37, 7, 4], [], [7, 43, 47, 41, 8, 4], [], [13, 41, 23, 3, 9, 6], [], [3, 47, 79, 37, 6, 4], [], [5, 47, 109, 41, 7, 4], [], [19, 41, 269, 47, 9, 5], [], [97, 3, 37, 181, 8, 4], [], [11, 47, 7, 5, 9, 6], [], [13, 47, 101, 41, 9, 5], []]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 84 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[3, 53, 97, 43, 6, 4], [], [5, 53, 11, 31, 8, 5], [], [103, 5, 5, 83, 9, 7], [], [109, 3, 73, 157, 8, 6], [], [23, 47, 59, 29, 10, 6], [], [13, 53, 179, 47, 9, 5], [], [3, 59, 163, 61, 4, 2], [], [5, 59, 41, 5, 8, 6], [], [3, 61, 181, 3, 2, 6], [], [5, 61, 179, 7, 7, 6], [], [67, 31, 31, 37, 11, 7], [], [73, 29, 71, 47, 11, 7], [], [59, 37, 137, 139, 11, 4]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 109 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[], [53, 41, 127, 19, 11, 7], [], [131, 3, 139, 137, 8, 7], [], [17, 61, 911, 31, 7, 6], [], [19, 61, 137, 67, 10, 5], [], [137, 3, 157, 149, 8, 7], [], [3, 71, 151, 13, 6, 6], [], [5, 71, 101, 17, 8, 6], [], [3, 73, 157, 47, 6, 5], [], [113, 19, 101, 181, 11, 6], [], [19, 67, 251, 41, 10, 6], [], [37, 59, 137, 5, 11, 7], [], [151, 3, 199, 241, 8, 6], []]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 134 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[37, 61, 211, 7, 11, 7], [], [3, 79, 223, 53, 4, 5], [], [5, 79, 269, 73, 7, 4], [], [7, 79, 43, 29, 9, 6], [], [157, 5, 659, 191, 7, 7], [], [11, 79, 359, 37, 9, 6], [], [13, 79, 5, 41, 10, 6], [], [7, 83, 71, 89, 9, 3], [], [29, 73, 71, 3, 11, 7], [], [19, 79, 479, 53, 10, 6], [], [173, 3, 457, 317, 6, 5], [], [3, 89, 13, 31, 8, 6], [], [89, 47, 89, 97, 12, 7]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 159 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[], [7, 89, 113, 71, 9, 5], [], [181, 3, 541, 109, 2, 8], [], [163, 13, 73, 83, 11, 8], [], [13, 89, 647, 83, 9, 5], [], [179, 7, 743, 109, 9, 8], [], [73, 61, 359, 79, 12, 7], [], [3, 97, 37, 71, 8, 5], [], [5, 97, 359, 43, 7, 6], [], [7, 97, 617, 47, 6, 6], [], [197, 3, 337, 269, 8, 7], [], [3, 101, 241, 43, 6, 6], [], [149, 29, 227, 71, 12, 8], []]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 184 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[7, 101, 197, 83, 9, 5], [], [5, 103, 5, 97, 9, 4], [], [11, 101, 89, 59, 10, 6], [], [181, 17, 1031, 251, 11, 7], [], [3, 107, 67, 97, 8, 4], [], [5, 107, 281, 53, 8, 6], [], [3, 109, 73, 83, 8, 5], [], [5, 109, 419, 103, 7, 4], [], [47, 89, 89, 151, 12, 5], [], [13, 107, 881, 5, 9, 7], [], [3, 113, 277, 103, 6, 4], [], [5, 113, 311, 59, 8, 6], [], [227, 3, 619, 449, 6, 3]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 209 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[], [229, 3, 433, 397, 8, 6], [], [227, 5, 113, 331, 10, 7], [], [229, 5, 1019, 431, 7, 5], [], [23, 109, 461, 139, 11, 4], [], [41, 101, 47, 151, 12, 5], [], [19, 113, 101, 23, 11, 7], [], [241, 3, 661, 229, 6, 8], [], [239, 5, 173, 227, 10, 8], [], [37, 107, 1913, 53, 11, 7], [], [239, 7, 1163, 229, 9, 8], [], [41, 107, 293, 61, 12, 7], [], [3, 127, 127, 5, 8, 7], []]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 234 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[113, 73, 59, 43, 13, 8], [], [251, 5, 233, 251, 10, 8], [], [157, 53, 131, 239, 13, 7], [], [3, 131, 139, 73, 8, 6], [], [101, 83, 193, 29, 13, 8], [], [103, 83, 359, 257, 13, 5], [], [17, 127, 113, 97, 11, 6], [], [179, 47, 223, 149, 13, 8], [], [181, 47, 317, 281, 13, 7], [], [3, 137, 157, 79, 8, 6], [], [17, 131, 181, 37, 11, 7], [], [3, 139, 163, 17, 8, 7], [], [197, 43, 281, 181, 13, 8]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 259 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[], [83, 101, 193, 11, 13, 8], [], [281, 3, 829, 53, 4, 9], [], [83, 103, 359, 13, 13, 8], [], [17, 137, 283, 43, 11, 7], [], [79, 107, 263, 137, 13, 7], [], [17, 139, 317, 109, 11, 6], [], [223, 37, 61, 227, 13, 8], [], [73, 113, 59, 3, 13, 8], [], [3, 149, 193, 139, 8, 4], [], [229, 37, 283, 239, 13, 8], [], [3, 151, 199, 29, 8, 7], [], [293, 7, 5, 337, 11, 8], []]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 284 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[7, 151, 547, 37, 9, 7], [], [13, 149, 1427, 47, 9, 7], [], [239, 37, 653, 3, 13, 9], [], [17, 149, 487, 151, 11, 5], [], [3, 157, 409, 131, 6, 5], [], [17, 151, 521, 181, 11, 2], [], [307, 7, 103, 109, 11, 9], [], [317, 3, 937, 509, 4, 7], [], [311, 7, 131, 373, 11, 8], [], [29, 149, 227, 79, 12, 7], [], [3, 163, 487, 41, 2, 7], [], [269, 31, 149, 313, 13, 8], [], [271, 31, 211, 61, 13, 9]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 309 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[], [61, 137, 167, 3, 13, 8], [], [59, 139, 11, 193, 13, 6], [], [13, 163, 73, 61, 11, 7], [], [283, 29, 17, 83, 13, 9], [], [281, 31, 521, 337, 13, 8], [], [331, 7, 271, 157, 11, 9], [], [337, 5, 1559, 167, 7, 9], [], [3, 173, 457, 163, 6, 4], [], [293, 29, 307, 103, 13, 9], [], [347, 3, 19, 569, 10, 7], [], [29, 163, 4217, 157, 9, 6], [], [59, 149, 601, 11, 13, 8], []]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 334 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[353, 3, 37, 197, 10, 9], [], [3, 179, 283, 181, 8, 2], [], [349, 7, 397, 193, 11, 9], [], [3, 181, 541, 59, 2, 7], [], [53, 157, 131, 7, 13, 8], [], [191, 89, 617, 439, 14, 5], [], [13, 179, 281, 173, 11, 5], [], [359, 7, 467, 661, 11, 6], [], [13, 181, 307, 79, 11, 7], [], [367, 5, 1709, 227, 7, 9], [], [53, 163, 449, 13, 13, 8], [], [23, 179, 23, 97, 12, 7], [], [349, 17, 5807, 587, 7, 7]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 359 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[], [3, 191, 571, 181, 2, 4], [], [53, 167, 661, 17, 13, 8], [], [383, 3, 127, 257, 10, 9], [], [5, 193, 839, 139, 7, 6], [], [271, 61, 149, 347, 14, 8], [], [389, 3, 1153, 269, 4, 9], [], [3, 197, 337, 139, 8, 6], [], [281, 59, 197, 109, 14, 9], [], [7, 197, 1373, 83, 3, 7], [], [389, 7, 677, 769, 11, 4], [], [47, 179, 223, 17, 13, 8], [], [401, 3, 181, 293, 10, 9], []]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 384 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[47, 181, 317, 19, 13, 8], [], [13, 199, 541, 97, 11, 7], [], [19, 197, 1697, 107, 11, 7], [], [409, 3, 1213, 757, 4, 6], [], [311, 53, 101, 163, 14, 9], [], [373, 23, 389, 257, 13, 9], [], [23, 199, 2531, 181, 11, 6], [], [317, 53, 419, 431, 14, 8], [], [43, 191, 23, 149, 13, 7], [], [421, 3, 241, 829, 10, 4], [], [43, 193, 109, 23, 13, 8], [], [421, 5, 59, 719, 11, 7], [], [47, 193, 881, 31, 13, 8]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 409 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[], [389, 23, 757, 673, 13, 7], [], [43, 197, 281, 251, 13, 5], [], [433, 3, 277, 613, 10, 8], [], [43, 199, 367, 29, 13, 8], [], [397, 23, 941, 809, 13, 3], [], [431, 7, 971, 613, 11, 8], [], [401, 23, 1033, 313, 13, 9], [], [3, 223, 607, 101, 6, 7], [], [5, 223, 1109, 229, 3, 2], [], [359, 47, 491, 509, 14, 8], [], [449, 3, 1093, 389, 8, 9], [], [3, 227, 619, 229, 6, 2], []]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 434 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[5, 227, 113, 109, 10, 7], [], [3, 229, 433, 107, 8, 7], [], [41, 211, 461, 37, 13, 8], [], [43, 211, 883, 41, 13, 8], [], [457, 5, 239, 887, 11, 5], [], [463, 3, 367, 673, 10, 8], [], [433, 19, 37, 373, 13, 9], [], [463, 5, 269, 419, 11, 9], [], [461, 7, 1181, 673, 11, 8], [], [19, 229, 257, 11, 12, 8], [], [13, 233, 983, 3, 11, 8], [], [3, 239, 463, 181, 8, 6], [], [37, 223, 61, 41, 13, 8]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 459 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[], [3, 241, 661, 239, 6, 3], [], [41, 223, 953, 241, 13, 6], [], [479, 5, 349, 947, 11, 4], [], [13, 239, 1061, 137, 11, 7], [], [479, 7, 1307, 709, 11, 8], [], [37, 229, 283, 47, 13, 8], [], [487, 5, 389, 467, 11, 9], [], [17, 241, 3, 19, 12, 8], [], [463, 19, 607, 433, 13, 9], [], [37, 233, 431, 179, 13, 7], [], [3, 251, 499, 193, 8, 6], [], [5, 251, 233, 5, 10, 8], []]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 484 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[499, 5, 449, 491, 11, 9], [], [53, 229, 3947, 79, 13, 8], [], [431, 41, 1289, 647, 14, 8], [], [241, 137, 251, 107, 15, 9], [], [3, 257, 709, 7, 6, 8], [], [17, 251, 173, 29, 12, 8], [], [223, 149, 461, 83, 15, 9], [], [509, 7, 3533, 769, 5, 8], [], [491, 17, 157, 487, 13, 9], [], [521, 3, 541, 1013, 10, 5], [], [3, 263, 727, 13, 6, 8], [], [5, 263, 293, 17, 10, 8], [], [199, 167, 467, 53, 15, 9]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 509 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[], [521, 7, 1601, 1033, 11, 4], [], [191, 173, 277, 43, 15, 9], [], [37, 251, 1097, 197, 13, 7], [], [503, 19, 1367, 769, 13, 8], [], [509, 17, 463, 11, 13, 10], [], [3, 271, 751, 149, 6, 7], [], [541, 3, 601, 61, 10, 10], [], [71, 239, 587, 317, 14, 6], [], [373, 89, 431, 827, 15, 3], [], [547, 3, 619, 73, 10, 10], [], [173, 191, 277, 281, 15, 8], [], [3, 277, 577, 251, 8, 5], []]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 534 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[5, 277, 1259, 31, 7, 8], [], [383, 89, 1321, 599, 15, 8], [], [557, 3, 1609, 1109, 6, 3], [], [167, 199, 467, 277, 15, 8], [], [5, 281, 383, 163, 10, 7], [], [3, 283, 787, 257, 6, 5], [], [5, 283, 1289, 37, 7, 8], [], [31, 271, 211, 269, 13, 6], [], [409, 83, 1181, 389, 15, 9], [], [571, 3, 691, 1129, 10, 4], [], [17, 281, 683, 59, 12, 8], [], [571, 5, 809, 1019, 11, 7], [], [577, 3, 709, 1093, 10, 6]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 559 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[], [31, 277, 397, 83, 13, 8], [], [577, 5, 839, 647, 11, 9], [], [3, 293, 877, 43, 2, 8], [], [5, 293, 443, 47, 10, 8], [], [7, 293, 5, 179, 11, 7], [], [29, 283, 17, 277, 13, 6], [], [151, 223, 907, 13, 15, 9], [], [593, 3, 757, 677, 10, 9], [], [587, 7, 2063, 157, 11, 10], [], [61, 271, 149, 137, 14, 8], [], [151, 227, 1511, 17, 15, 9], [], [461, 73, 887, 739, 15, 8], []]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 584 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[463, 73, 1033, 487, 15, 9], [], [577, 17, 1619, 659, 13, 9], [], [607, 3, 1567, 193, 8, 10], [], [29, 293, 307, 223, 13, 7], [], [3, 307, 859, 281, 6, 5], [], [137, 241, 251, 3, 15, 9], [], [59, 281, 197, 271, 14, 7], [], [613, 5, 1019, 719, 11, 9], [], [3, 311, 919, 61, 4, 8], [], [61, 283, 881, 149, 14, 8], [], [7, 311, 131, 197, 11, 7], [], [5, 313, 1439, 67, 7, 8], [], [619, 7, 239, 733, 12, 9]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 609 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[], [601, 17, 2027, 1091, 13, 7], [], [3, 317, 937, 67, 4, 8], [], [5, 317, 563, 71, 10, 8], [], [631, 5, 1109, 1259, 11, 3], [], [29, 307, 6857, 109, 11, 8], [], [587, 29, 641, 179, 14, 10], [], [641, 3, 1669, 773, 8, 9], [], [643, 3, 907, 1033, 10, 8], [], [29, 311, 829, 113, 13, 8], [], [647, 3, 919, 1289, 10, 3], [], [29, 313, 887, 307, 13, 6], [], [631, 13, 13, 251, 13, 10], []]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 634 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[653, 3, 937, 797, 10, 9], [], [647, 7, 4019, 277, 9, 10], [], [653, 5, 2243, 1279, 10, 5], [], [31, 317, 1637, 251, 13, 7], [], [41, 313, 4643, 139, 13, 8], [], [7, 331, 271, 89, 11, 8], [], [661, 5, 1259, 1319, 11, 3], [], [659, 7, 4583, 1069, 5, 8], [], [53, 311, 101, 353, 14, 6], [], [3, 337, 757, 311, 8, 5], [], [673, 3, 997, 1093, 10, 8], [], [7, 337, 313, 223, 11, 7], [], [677, 3, 1009, 1229, 10, 7]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 659 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[], [11, 337, 3581, 103, 7, 8], [], [53, 317, 419, 167, 14, 8], [], [683, 3, 3, 857, 11, 9], [], [29, 331, 1409, 373, 13, 4], [], [19, 337, 2309, 311, 12, 6], [], [577, 59, 1277, 701, 15, 9], [], [3, 347, 19, 97, 10, 8], [], [5, 347, 1481, 101, 8, 8], [], [7, 347, 383, 233, 11, 7], [], [29, 337, 1583, 139, 13, 8], [], [7, 349, 397, 107, 11, 8], [], [701, 3, 2089, 1277, 4, 7], []]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 684 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[3, 353, 37, 103, 10, 8], [], [13, 349, 443, 311, 12, 6], [], [7, 353, 2441, 239, 5, 7], [], [709, 3, 1873, 397, 8, 10], [], [659, 29, 2729, 1091, 14, 8], [], [709, 5, 1499, 911, 11, 9], [], [107, 307, 83, 457, 15, 6], [], [5, 359, 773, 113, 10, 8], [], [619, 53, 41, 1163, 15, 7], [], [29, 349, 1931, 151, 13, 8], [], [347, 191, 743, 373, 16, 9], [], [13, 359, 2621, 257, 11, 7], [], [727, 3, 2179, 433, 2, 10]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 709 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[], [421, 157, 563, 487, 16, 9], [], [631, 53, 677, 1187, 15, 7], [], [5, 367, 1709, 313, 7, 6], [], [23, 359, 67, 149, 13, 8], [], [733, 5, 1619, 1439, 11, 5], [], [739, 3, 2203, 457, 4, 10], [], [13, 367, 677, 137, 12, 8], [], [3, 373, 97, 251, 10, 7], [], [17, 367, 6113, 337, 7, 6], [], [479, 137, 89, 71, 16, 10], [], [709, 23, 8117, 929, 13, 9], [], [23, 367, 251, 157, 13, 8], []]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 734 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[277, 241, 1223, 283, 16, 9], [], [3, 379, 883, 257, 8, 7], [], [757, 3, 1249, 1453, 10, 6], [], [47, 359, 491, 197, 14, 8], [], [761, 3, 2029, 1013, 8, 9], [], [3, 383, 127, 373, 10, 4], [], [761, 5, 1759, 503, 11, 10], [], [751, 11, 71, 1481, 13, 5], [], [17, 379, 4397, 157, 11, 8], [], [251, 263, 479, 509, 16, 8], [], [757, 11, 137, 1013, 13, 9], [], [3, 389, 1153, 139, 4, 8], [], [761, 11, 181, 509, 13, 10]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 759 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[], [7, 389, 677, 401, 11, 1], [], [29, 379, 2801, 181, 13, 8], [], [23, 383, 619, 173, 13, 8], [], [13, 389, 3011, 383, 11, 5], [], [787, 3, 2347, 1321, 4, 8], [], [701, 47, 181, 937, 15, 9], [], [3, 397, 937, 401, 8, 1], [], [5, 397, 1979, 151, 3, 8], [], [7, 397, 733, 283, 11, 7], [], [709, 47, 557, 953, 15, 9], [], [3, 401, 181, 151, 10, 8], [], [5, 401, 983, 283, 10, 7], []]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 784 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[7, 401, 761, 383, 11, 5], [], [797, 7, 3533, 577, 11, 10], [], [11, 401, 317, 167, 12, 8], [], [13, 401, 3167, 419, 11, 3], [], [23, 397, 941, 379, 13, 6], [], [797, 11, 577, 1093, 13, 9], [], [3, 409, 1213, 383, 4, 5], [], [5, 409, 2039, 163, 3, 8], [], [23, 401, 1033, 191, 13, 8], [], [61, 383, 15173, 503, 13, 1], [], [11, 409, 3989, 367, 9, 6], [], [809, 11, 709, 1117, 13, 9], [], [823, 5, 2069, 1523, 11, 7]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 809 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[], [89, 373, 431, 487, 15, 6], [], [211, 313, 509, 223, 16, 9], [], [829, 5, 2099, 1151, 11, 9], [], [23, 409, 1217, 199, 13, 8], [], [41, 401, 59, 227, 14, 8], [], [3, 421, 241, 419, 10, 3], [], [5, 421, 59, 367, 11, 6], [], [839, 5, 101, 659, 12, 10], [], [829, 11, 929, 1637, 13, 5], [], [839, 7, 5843, 661, 5, 10], [], [653, 101, 419, 383, 16, 10], [], [823, 17, 5801, 1151, 13, 9], []]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 834 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[853, 3, 2557, 1453, 2, 8], [], [839, 11, 1039, 1433, 13, 8], [], [857, 3, 1549, 1709, 10, 3], [], [3, 431, 271, 181, 10, 8], [], [5, 431, 109, 313, 11, 7], [], [3, 433, 277, 311, 10, 7], [], [5, 433, 2039, 379, 7, 6], [], [11, 431, 647, 197, 12, 8], [], [853, 11, 1193, 1709, 13, 3], [], [11, 433, 4253, 199, 9, 8], [], [41, 419, 797, 373, 14, 7], [], [3, 439, 1063, 317, 8, 7], [], [5, 439, 149, 193, 11, 8]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 859 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[], [19, 433, 37, 439, 13, 5], [], [881, 3, 1621, 1637, 10, 7], [], [3, 443, 307, 193, 10, 8], [], [881, 5, 311, 743, 12, 10], [], [7, 443, 2591, 449, 9, 3], [], [17, 439, 5417, 409, 11, 6], [], [19, 439, 151, 349, 13, 7], [], [97, 401, 6131, 83, 15, 9], [], [3, 449, 1093, 199, 8, 8], [], [5, 449, 199, 331, 11, 7], [], [19, 443, 227, 353, 13, 7], [], [881, 13, 11423, 751, 5, 10], []]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 884 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[887, 11, 1567, 761, 13, 10], [], [829, 41, 1223, 1187, 15, 9], [], [907, 3, 1699, 1753, 10, 6], [], [877, 19, 281, 1709, 14, 6], [], [3, 457, 349, 431, 10, 5], [], [5, 457, 239, 211, 11, 8], [], [743, 89, 593, 1063, 16, 9], [], [829, 47, 6197, 1193, 15, 9], [], [3, 461, 1129, 211, 8, 8], [], [5, 461, 1283, 439, 10, 5], [], [3, 463, 367, 461, 10, 3], [], [5, 463, 269, 409, 11, 6], [], [11, 461, 977, 227, 12, 8]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 909 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[], [853, 41, 2207, 1619, 15, 7], [], [3, 467, 379, 409, 10, 6], [], [41, 449, 2027, 19, 14, 9], [], [19, 461, 569, 467, 13, 5], [], [937, 3, 1789, 853, 10, 10], [], [19, 463, 607, 373, 13, 7], [], [941, 3, 1801, 1373, 10, 9], [], [107, 421, 12281, 379, 15, 8], [], [929, 11, 2029, 1613, 13, 8], [], [19, 467, 683, 503, 13, 1], [], [29, 463, 5237, 457, 13, 6], [], [947, 5, 641, 1867, 12, 5], []]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 934 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[953, 3, 2797, 1877, 6, 5], [], [887, 37, 53, 787, 15, 10], [], [5, 479, 349, 233, 11, 8], [], [7, 479, 1307, 461, 11, 5], [], [929, 19, 9461, 853, 13, 10], [], [167, 401, 1433, 223, 16, 9], [], [73, 449, 11, 83, 15, 9], [], [967, 3, 1879, 1873, 10, 6], [], [809, 83, 1613, 677, 16, 10], [], [3, 487, 439, 461, 10, 5], [], [5, 487, 389, 241, 11, 8], [], [971, 5, 761, 1931, 12, 4], [], [977, 3, 2677, 1949, 8, 3]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 959 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[], [3, 491, 1459, 241, 4, 8], [], [5, 491, 409, 373, 11, 7], [], [967, 11, 2447, 1433, 13, 9], [], [17, 487, 89, 457, 13, 6], [], [983, 5, 821, 947, 12, 10], [], [73, 461, 887, 479, 15, 7], [], [71, 463, 107, 349, 15, 8], [], [17, 491, 157, 13, 13, 9], [], [3, 499, 1483, 503, 4, 1], [], [929, 37, 1607, 1831, 15, 6], [], [7, 499, 1447, 257, 11, 8], [], [997, 5, 2939, 1487, 11, 9], []]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 984 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `9 ≤ n ≤ 1008` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 9 ≤ n) (h2 : n ≤ 1008) : ∃ x, good n x = true := by
  by_cases c0 : n < 34
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 59
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 84
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 109
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 134
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 159
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 184
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 209
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 234
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 259
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 284
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 309
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 334
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 359
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 384
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 409
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 434
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 459
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 484
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 509
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 534
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 559
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 584
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 609
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 634
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 659
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 684
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 709
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 734
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 759
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 784
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 809
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 834
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 859
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 884
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 909
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 934
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 959
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 984
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.ALemoine_lemoine_conjecture_extensionTab

open OMA.ALemoine_lemoine_conjecture_extensionTab in
theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_extension_R1.H1 := by
  intro n hn odd hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact good_sound n w hn odd hw
