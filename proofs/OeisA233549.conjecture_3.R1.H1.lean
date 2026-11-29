import OMAReductions.R_OeisA233549_conjecture_3_R1
import Mathlib

-- Step OeisA233549.conjecture_3.R1.H1: hypothesis H1 of reduction OeisA233549.conjecture_3.R1
-- Credit: @prathameshnium. Finite check for 4 ≤ n ≤ 403.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 253956097.

/-! Step OeisA233549.conjecture_3.R1.H1. -/

namespace OMA.AOeisA233549_conjecture_3Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `15938` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 15938 2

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
  have hnd := noDiv_sound p 15938 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [p] => (decide (p < n) && (isPrimeB (p) && isPrimeB (((p + 1) * (n - p).totient) ^ 2 + 1)))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := (Nat.beq n 9 || (Nat.beq n 16 || core n w))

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
    ∃ p < n, p.Prime ∧ Nat.Prime (((p + 1) * (n - p).totient) ^ 2 + 1) := by
  unfold core at h
  split at h
  next p =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2⟩ := h
    exact ⟨p, a0, isPrimeB_sound _ a1, isPrimeB_sound _ a2⟩
  next => exact absurd h Bool.false_ne_true

theorem good_sound (n : ℕ) (w : List ℕ) (hn : 3 < n) (hne9 : n ≠ 9) (hne16 : n ≠ 16)
    (h : good n w = true) : ∃ p < n, p.Prime ∧ Nat.Prime (((p + 1) * (n - p).totient) ^ 2 + 1) := by
  simp only [good, Bool.or_eq_true] at h
  rcases h with h | h | h
  · rw [Nat.beq_eq] at h; exact absurd h hne9
  · rw [Nat.beq_eq] at h; exact absurd h hne16
  · exact core_sound n w h

/-! One witness for each `n = 4, …, 403`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[3], [3], [2], [5], [2], [], [7], [3], [3], [3], [13], [13], [], [2], [2], [5], [19], [19], [2], [2], [23], [23], [2], [13], [2]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 4 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[2], [2], [2], [2], [2], [3], [19], [5], [19], [2], [29], [2], [29], [19], [2], [2], [41], [5], [41], [2], [5], [3], [2], [43], [7]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 29 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[53], [53], [2], [2], [3], [29], [2], [13], [59], [59], [2], [3], [7], [61], [17], [7], [3], [5], [3], [7], [73], [73], [5], [2], [3]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 54 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[2], [3], [61], [79], [79], [83], [83], [71], [5], [2], [47], [89], [89], [89], [89], [17], [3], [3], [3], [7], [23], [2], [2], [2], [3]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 79 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[101], [101], [11], [101], [2], [7], [109], [109], [2], [3], [109], [5], [11], [2], [7], [3], [103], [109], [3], [11], [2], [2], [2], [3], [3]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 104 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[11], [127], [3], [11], [127], [2], [3], [5], [5], [19], [3], [3], [3], [139], [5], [2], [3], [11], [7], [31], [23], [149], [149], [2], [3]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 129 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[11], [5], [2], [3], [5], [7], [13], [17], [5], [3], [151], [5], [2], [2], [157], [11], [151], [17], [13], [3], [5], [5], [11], [3], [2]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 154 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[11], [179], [179], [5], [173], [11], [173], [2], [7], [2], [3], [5], [11], [5], [2], [191], [3], [7], [3], [3], [5], [2], [3], [2], [2]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 179 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[2], [3], [179], [3], [2], [5], [5], [3], [191], [5], [5], [2], [7], [7], [23], [5], [23], [11], [2], [2], [223], [223], [17], [3], [53]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 204 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[5], [229], [229], [2], [11], [229], [7], [11], [7], [233], [3], [239], [239], [5], [3], [3], [5], [5], [239], [2], [239], [3], [7], [2], [3]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 229 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[239], [7], [229], [2], [2], [7], [17], [23], [3], [3], [263], [263], [2], [5], [19], [23], [269], [269], [7], [7], [2], [271], [3], [3], [2]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 254 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[5], [277], [277], [11], [3], [283], [283], [2], [23], [3], [19], [5], [3], [5], [2], [7], [3], [17], [2], [293], [3], [2], [5], [2], [293]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 279 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[7], [293], [31], [3], [3], [3], [5], [5], [3], [2], [313], [313], [5], [5], [3], [5], [317], [317], [2], [2], [2], [2], [311], [313], [3]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 304 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[23], [3], [7], [2], [5], [3], [23], [3], [19], [13], [3], [317], [5], [2], [5], [331], [19], [3], [17], [3], [7], [349], [349], [349], [347]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 329 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[3], [349], [29], [3], [353], [2], [11], [353], [19], [3], [359], [5], [7], [3], [5], [5], [353], [3], [3], [3], [5], [5], [7], [11], [7]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 354 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[5], [29], [13], [379], [3], [383], [383], [2], [5], [2], [13], [2], [367], [389], [3], [79], [5], [331], [3], [13], [5], [2], [17], [3], [7]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 379 w15 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `4 ≤ n ≤ 403` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 4 ≤ n) (h2 : n ≤ 403) : ∃ x, good n x = true := by
  by_cases c0 : n < 29
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 54
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 79
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 104
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 129
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 154
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 179
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 204
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 229
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 254
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 279
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 304
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 329
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 354
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 379
  · exact chunk ok14 len14 (by omega) (by omega)
  exact chunk ok15 len15 (by omega) (by omega)

end OMA.AOeisA233549_conjecture_3Tab

open OMA.AOeisA233549_conjecture_3Tab in
theorem OMA.solution : OMA.R_OeisA233549_conjecture_3_R1.H1 := by
  intro n hn hne9 hne16 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact good_sound n w hn hne9 hne16 hw
