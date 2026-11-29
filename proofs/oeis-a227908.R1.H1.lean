import OMAReductions.R_oeis_a227908_R1
import Mathlib

-- Step oeis-a227908.R1.H1: hypothesis H1 of reduction oeis-a227908.R1
-- Credit: @prathameshnium. Finite check for 1 ≤ n ≤ 643.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 1560901.

/-! Step oeis-a227908.R1.H1. -/

namespace OMA.Aoeis_a227908Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `1251` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 1251 2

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
  have hnd := noDiv_sound p 1251 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [p, q] => (isPrimeB (p) && (isPrimeB (q) && (decide (p + q = 2 * n) && isPrimeB ((p - 1) ^ 2 + q ^ 2))))
  | _ => false

def good (n : ℕ) (w : List ℕ) : Bool := (!(decide (n ∉ ({1, 16, 292} : Finset ℕ))) || core n w)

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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime := by
  unfold core at h
  split at h
  next p q =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3⟩ := h
    exact ⟨p, q, isPrimeB_sound _ a0, isPrimeB_sound _ a1, a2, isPrimeB_sound _ a3⟩
  next => exact absurd h Bool.false_ne_true

theorem good_sound (n : ℕ) (w : List ℕ) (hh0 : 1 ≤ n) (hh1 : n ∉ ({1, 16, 292} : Finset ℕ))
    (h : good n w = true) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime := by
  simp only [good, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd hh1 (by simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using h)
  · exact core_sound n w h

/-! One witness for each `n = 1, …, 643`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[], [2, 2], [3, 3], [3, 5], [3, 7], [7, 5], [11, 3], [3, 13], [7, 11], [3, 17], [17, 5], [11, 13], [7, 19], [11, 17], [11, 19], [], [5, 29], [5, 31], [7, 31], [3, 37], [11, 31], [31, 13], [5, 41], [17, 31], [3, 47]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 1 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[41, 11], [11, 43], [13, 43], [11, 47], [31, 29], [31, 31], [11, 53], [7, 59], [31, 37], [3, 67], [11, 61], [31, 43], [3, 73], [7, 71], [73, 7], [29, 53], [5, 79], [7, 79], [17, 71], [23, 67], [19, 73], [5, 89], [23, 73], [61, 37], [3, 97]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 26 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[19, 83], [31, 73], [3, 103], [37, 71], [73, 37], [11, 101], [5, 109], [13, 103], [11, 107], [11, 109], [61, 61], [101, 23], [23, 103], [61, 67], [23, 107], [19, 113], [61, 73], [47, 89], [11, 127], [3, 137], [29, 113], [31, 113], [19, 127], [11, 137], [11, 139]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 51 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[109, 43], [41, 113], [5, 151], [31, 127], [53, 107], [11, 151], [151, 13], [3, 163], [11, 157], [3, 167], [71, 101], [11, 163], [13, 163], [41, 137], [41, 139], [19, 163], [5, 179], [7, 179], [7, 181], [11, 179], [19, 173], [181, 13], [3, 193], [31, 167], [61, 139]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 76 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[29, 173], [31, 173], [67, 139], [71, 137], [13, 197], [19, 193], [101, 113], [5, 211], [37, 181], [23, 197], [11, 211], [31, 193], [47, 179], [17, 211], [73, 157], [149, 83], [5, 229], [3, 233], [71, 167], [11, 229], [19, 223], [131, 113], [17, 229], [37, 211], [11, 239]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 101 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[29, 223], [61, 193], [23, 233], [17, 241], [61, 199], [29, 233], [41, 223], [73, 193], [41, 227], [71, 199], [61, 211], [41, 233], [13, 263], [7, 271], [3, 277], [19, 263], [211, 73], [5, 281], [11, 277], [13, 277], [41, 251], [71, 223], [3, 293], [101, 197], [23, 277]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 126 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[61, 241], [41, 263], [29, 277], [151, 157], [3, 307], [31, 281], [31, 283], [3, 313], [7, 311], [3, 317], [11, 311], [41, 283], [19, 307], [47, 281], [53, 277], [61, 271], [251, 83], [23, 313], [7, 331], [71, 269], [11, 331], [31, 313], [29, 317], [37, 311], [3, 347]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 151 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[41, 311], [61, 293], [43, 313], [47, 311], [43, 317], [151, 211], [71, 293], [13, 353], [61, 307], [11, 359], [59, 313], [151, 223], [3, 373], [11, 367], [31, 349], [131, 251], [31, 353], [7, 379], [71, 317], [23, 367], [61, 331], [5, 389], [7, 389], [31, 367], [53, 347]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 176 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[191, 211], [181, 223], [5, 401], [127, 281], [31, 379], [59, 353], [41, 373], [7, 409], [191, 227], [11, 409], [139, 283], [71, 353], [5, 421], [61, 367], [71, 359], [79, 353], [241, 193], [47, 389], [7, 431], [103, 337], [59, 383], [5, 439], [7, 439], [47, 401], [31, 419]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 201 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[31, 421], [101, 353], [17, 439], [37, 421], [11, 449], [29, 433], [31, 433], [3, 463], [7, 461], [13, 457], [29, 443], [11, 463], [19, 457], [17, 461], [13, 467], [199, 283], [131, 353], [23, 463], [151, 337], [3, 487], [29, 463], [61, 433], [29, 467], [7, 491], [13, 487]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 226 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[101, 401], [5, 499], [3, 503], [17, 491], [31, 479], [79, 433], [11, 503], [13, 503], [151, 367], [41, 479], [31, 491], [61, 463], [23, 503], [37, 491], [73, 457], [41, 491], [11, 523], [97, 439], [47, 491], [53, 487], [109, 433], [101, 443], [43, 503], [7, 541], [3, 547]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 251 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[31, 521], [181, 373], [53, 503], [37, 521], [181, 379], [71, 491], [41, 523], [109, 457], [107, 461], [61, 509], [151, 421], [131, 443], [5, 571], [31, 547], [3, 577], [11, 571], [], [23, 563], [11, 577], [43, 547], [89, 503], [131, 463], [3, 593], [131, 467], [31, 569]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 276 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[31, 571], [11, 593], [5, 601], [7, 601], [3, 607], [71, 541], [151, 463], [3, 613], [61, 557], [13, 607], [131, 491], [31, 593], [19, 607], [41, 587], [11, 619], [349, 283], [251, 383], [17, 619], [61, 577], [131, 509], [11, 631], [181, 463], [53, 593], [17, 631], [31, 619]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 301 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[191, 461], [41, 613], [193, 463], [11, 647], [53, 607], [61, 601], [5, 659], [13, 653], [7, 661], [53, 617], [41, 631], [61, 613], [23, 653], [47, 631], [3, 677], [41, 641], [11, 673], [13, 673], [71, 617], [31, 659], [79, 613], [101, 593], [5, 691], [7, 691], [41, 659]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 326 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[41, 661], [241, 463], [5, 701], [31, 677], [163, 547], [11, 701], [61, 653], [7, 709], [41, 677], [11, 709], [109, 613], [5, 719], [17, 709], [97, 631], [11, 719], [41, 691], [61, 673], [17, 719], [11, 727], [13, 727], [41, 701], [5, 739], [3, 743], [131, 617], [31, 719]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 351 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[79, 673], [71, 683], [5, 751], [67, 691], [101, 659], [29, 733], [601, 163], [89, 677], [17, 751], [31, 739], [29, 743], [5, 769], [313, 463], [257, 521], [173, 607], [241, 541], [41, 743], [13, 773], [97, 691], [3, 787], [19, 773], [151, 643], [53, 743], [37, 761], [31, 769]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 376 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[101, 701], [71, 733], [19, 787], [11, 797], [13, 797], [61, 751], [131, 683], [19, 797], [61, 757], [173, 647], [61, 761], [151, 673], [3, 823], [31, 797], [3, 827], [59, 773], [191, 643], [7, 829], [41, 797], [11, 829], [109, 733], [461, 383], [7, 839], [157, 691], [293, 557]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 401 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[31, 821], [31, 823], [3, 853], [31, 827], [241, 619], [431, 431], [5, 859], [97, 769], [11, 857], [11, 859], [19, 853], [311, 563], [47, 829], [127, 751], [23, 857], [131, 751], [61, 823], [3, 883], [211, 677], [13, 877], [71, 821], [71, 823], [19, 877], [251, 647], [71, 829]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 426 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[151, 751], [251, 653], [23, 883], [97, 811], [113, 797], [59, 853], [61, 853], [233, 683], [97, 821], [13, 907], [41, 881], [71, 853], [19, 907], [17, 911], [73, 857], [199, 733], [431, 503], [53, 883], [211, 727], [53, 887], [61, 881], [421, 523], [5, 941], [7, 941], [13, 937]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 451 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[89, 863], [181, 773], [3, 953], [17, 941], [13, 947], [79, 883], [191, 773], [13, 953], [31, 937], [3, 967], [19, 953], [241, 733], [5, 971], [11, 967], [73, 907], [29, 953], [101, 883], [3, 983], [17, 971], [53, 937], [139, 853], [11, 983], [5, 991], [7, 991], [3, 997]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 476 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[19, 983], [181, 823], [29, 977], [17, 991], [241, 769], [101, 911], [5, 1009], [139, 877], [71, 947], [73, 947], [31, 991], [251, 773], [13, 1013], [37, 991], [191, 839], [79, 953], [151, 883], [5, 1031], [67, 971], [31, 1009], [71, 971], [61, 983], [37, 1009], [101, 947], [11, 1039]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 501 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[199, 853], [101, 953], [17, 1039], [61, 997], [131, 929], [41, 1021], [331, 733], [53, 1013], [37, 1031], [163, 907], [59, 1013], [5, 1069], [37, 1039], [131, 947], [41, 1039], [19, 1063], [131, 953], [37, 1049], [67, 1021], [3, 1087], [41, 1051], [61, 1033], [167, 929], [191, 907], [31, 1069]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 526 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[11, 1091], [41, 1063], [19, 1087], [11, 1097], [101, 1009], [61, 1051], [5, 1109], [19, 1097], [67, 1051], [3, 1117], [59, 1063], [31, 1093], [3, 1123], [31, 1097], [13, 1117], [29, 1103], [31, 1103], [43, 1093], [257, 881], [43, 1097], [79, 1063], [41, 1103], [37, 1109], [31, 1117], [41, 1109]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 551 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[29, 1123], [271, 883], [53, 1103], [7, 1151], [31, 1129], [101, 1061], [11, 1153], [43, 1123], [227, 941], [83, 1087], [19, 1153], [11, 1163], [59, 1117], [157, 1021], [131, 1049], [19, 1163], [31, 1153], [5, 1181], [37, 1151], [73, 1117], [179, 1013], [101, 1093], [67, 1129], [11, 1187], [71, 1129]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 576 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[151, 1051], [101, 1103], [43, 1163], [7, 1201], [191, 1019], [31, 1181], [181, 1033], [29, 1187], [17, 1201], [181, 1039], [59, 1163], [31, 1193], [13, 1213], [11, 1217], [43, 1187], [19, 1213], [11, 1223], [5, 1231], [37, 1201], [3, 1237], [11, 1231], [211, 1033], [53, 1193], [17, 1231], [13, 1237]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 601 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[59, 1193], [101, 1153], [7, 1249], [107, 1151], [43, 1217], [31, 1231], [251, 1013], [17, 1249], [37, 1231], [41, 1229], [181, 1091], [541, 733], [47, 1229], [41, 1237], [31, 1249], [89, 1193], [131, 1153], [163, 1123]]
theorem len25 : w25.length = 18 := rfl
theorem ok25 : checkList 626 w25 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `1 ≤ n ≤ 643` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 643) : ∃ x, good n x = true := by
  by_cases c0 : n < 26
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 51
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 76
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 101
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 126
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 151
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 176
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 201
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 226
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 251
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 276
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 301
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 326
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 351
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 376
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 401
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 426
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 451
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 476
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 501
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 526
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 551
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 576
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 601
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 626
  · exact chunk ok24 len24 (by omega) (by omega)
  exact chunk ok25 len25 (by omega) (by omega)

end OMA.Aoeis_a227908Tab

open OMA.Aoeis_a227908Tab in
theorem OMA.solution : OMA.R_oeis_a227908_R1.H1 := by
  intro n hh0 hh1 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact good_sound n w hh0 hh1 hw
