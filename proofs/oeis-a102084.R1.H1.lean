import OMAReductions.R_oeis_a102084_R1
import Mathlib

-- Step oeis-a102084.R1.H1: hypothesis H1 of reduction oeis-a102084.R1
-- Credit: @prathameshnium. Finite check for 2 ≤ n ≤ 1001.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 1999.

/-! Step oeis-a102084.R1.H1. -/

namespace OMA.Aoeis_a102084Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `46` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 46 2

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
  have hnd := noDiv_sound p 46 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [p, q] => (isPrimeB (p) && (isPrimeB (q) && decide (2 * n = p + q)))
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
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 2 * n = p + q := by
  unfold core at h
  split at h
  next p q =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2⟩ := h
    exact ⟨p, q, isPrimeB_sound _ a0, isPrimeB_sound _ a1, a2⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 2, …, 1001`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[2, 2], [3, 3], [3, 5], [3, 7], [5, 7], [3, 11], [3, 13], [5, 13], [3, 17], [3, 19], [5, 19], [3, 23], [5, 23], [7, 23], [3, 29], [3, 31], [5, 31], [7, 31], [3, 37], [5, 37], [3, 41], [3, 43], [5, 43], [3, 47], [5, 47]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 2 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[7, 47], [3, 53], [5, 53], [7, 53], [3, 59], [3, 61], [5, 61], [7, 61], [3, 67], [5, 67], [3, 71], [3, 73], [5, 73], [7, 73], [3, 79], [5, 79], [3, 83], [5, 83], [7, 83], [3, 89], [5, 89], [7, 89], [19, 79], [3, 97], [5, 97]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 27 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[3, 101], [3, 103], [5, 103], [3, 107], [3, 109], [5, 109], [3, 113], [5, 113], [7, 113], [13, 109], [11, 113], [13, 113], [19, 109], [3, 127], [5, 127], [3, 131], [5, 131], [7, 131], [3, 137], [3, 139], [5, 139], [7, 139], [11, 137], [11, 139], [3, 149]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 52 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[3, 151], [5, 151], [7, 151], [3, 157], [5, 157], [7, 157], [3, 163], [5, 163], [3, 167], [5, 167], [7, 167], [3, 173], [5, 173], [7, 173], [3, 179], [3, 181], [5, 181], [7, 181], [11, 179], [11, 181], [3, 191], [3, 193], [5, 193], [3, 197], [3, 199]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 77 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[5, 199], [7, 199], [11, 197], [11, 199], [13, 199], [3, 211], [5, 211], [7, 211], [23, 197], [11, 211], [13, 211], [3, 223], [5, 223], [3, 227], [3, 229], [5, 229], [3, 233], [5, 233], [7, 233], [3, 239], [3, 241], [5, 241], [7, 241], [11, 239], [11, 241]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 102 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[3, 251], [5, 251], [7, 251], [3, 257], [5, 257], [7, 257], [3, 263], [5, 263], [7, 263], [3, 269], [3, 271], [5, 271], [7, 271], [3, 277], [5, 277], [3, 281], [3, 283], [5, 283], [7, 283], [11, 281], [11, 283], [3, 293], [5, 293], [7, 293], [19, 283]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 127 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[11, 293], [13, 293], [31, 277], [3, 307], [5, 307], [3, 311], [3, 313], [5, 313], [3, 317], [5, 317], [7, 317], [13, 313], [11, 317], [13, 317], [19, 313], [3, 331], [5, 331], [7, 331], [3, 337], [5, 337], [7, 337], [29, 317], [11, 337], [3, 347], [3, 349]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 152 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[5, 349], [3, 353], [5, 353], [7, 353], [3, 359], [5, 359], [7, 359], [19, 349], [3, 367], [5, 367], [7, 367], [3, 373], [5, 373], [7, 373], [3, 379], [5, 379], [3, 383], [5, 383], [7, 383], [3, 389], [5, 389], [7, 389], [19, 379], [3, 397], [5, 397]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 177 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[3, 401], [5, 401], [7, 401], [13, 397], [3, 409], [5, 409], [7, 409], [17, 401], [11, 409], [3, 419], [3, 421], [5, 421], [7, 421], [11, 419], [11, 421], [3, 431], [3, 433], [5, 433], [7, 433], [3, 439], [5, 439], [3, 443], [5, 443], [7, 443], [3, 449]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 202 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[5, 449], [7, 449], [19, 439], [3, 457], [5, 457], [3, 461], [3, 463], [5, 463], [3, 467], [5, 467], [7, 467], [13, 463], [11, 467], [13, 467], [3, 479], [5, 479], [7, 479], [31, 457], [3, 487], [5, 487], [3, 491], [5, 491], [7, 491], [13, 487], [3, 499]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 227 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[5, 499], [3, 503], [5, 503], [7, 503], [3, 509], [5, 509], [7, 509], [19, 499], [11, 509], [13, 509], [3, 521], [3, 523], [5, 523], [7, 523], [11, 521], [11, 523], [13, 523], [17, 521], [17, 523], [19, 523], [3, 541], [5, 541], [7, 541], [3, 547], [5, 547]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 252 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[7, 547], [47, 509], [11, 547], [3, 557], [5, 557], [7, 557], [3, 563], [5, 563], [7, 563], [3, 569], [3, 571], [5, 571], [7, 571], [3, 577], [5, 577], [7, 577], [17, 569], [11, 577], [3, 587], [5, 587], [7, 587], [3, 593], [5, 593], [7, 593], [3, 599]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 277 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[3, 601], [5, 601], [7, 601], [3, 607], [5, 607], [7, 607], [3, 613], [5, 613], [3, 617], [3, 619], [5, 619], [7, 619], [11, 617], [11, 619], [13, 619], [3, 631], [5, 631], [7, 631], [23, 617], [11, 631], [3, 641], [3, 643], [5, 643], [3, 647], [5, 647]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 302 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[7, 647], [3, 653], [5, 653], [7, 653], [3, 659], [3, 661], [5, 661], [7, 661], [11, 659], [11, 661], [13, 661], [3, 673], [5, 673], [3, 677], [5, 677], [7, 677], [3, 683], [5, 683], [7, 683], [19, 673], [3, 691], [5, 691], [7, 691], [17, 683], [11, 691]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 327 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[3, 701], [5, 701], [7, 701], [19, 691], [3, 709], [5, 709], [7, 709], [17, 701], [11, 709], [3, 719], [5, 719], [7, 719], [19, 709], [3, 727], [5, 727], [7, 727], [3, 733], [5, 733], [7, 733], [3, 739], [5, 739], [3, 743], [5, 743], [7, 743], [13, 739]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 352 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[3, 751], [5, 751], [7, 751], [3, 757], [5, 757], [3, 761], [5, 761], [7, 761], [13, 757], [3, 769], [5, 769], [3, 773], [5, 773], [7, 773], [13, 769], [11, 773], [13, 773], [19, 769], [3, 787], [5, 787], [7, 787], [23, 773], [11, 787], [3, 797], [5, 797]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 377 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[7, 797], [19, 787], [11, 797], [13, 797], [3, 809], [3, 811], [5, 811], [7, 811], [11, 809], [11, 811], [3, 821], [3, 823], [5, 823], [3, 827], [3, 829], [5, 829], [7, 829], [11, 827], [11, 829], [3, 839], [5, 839], [7, 839], [19, 829], [11, 839], [13, 839]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 402 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[31, 823], [3, 853], [5, 853], [3, 857], [3, 859], [5, 859], [3, 863], [5, 863], [7, 863], [13, 859], [11, 863], [13, 863], [19, 859], [3, 877], [5, 877], [3, 881], [3, 883], [5, 883], [3, 887], [5, 887], [7, 887], [13, 883], [11, 887], [13, 887], [19, 883]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 427 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[17, 887], [19, 887], [31, 877], [3, 907], [5, 907], [3, 911], [5, 911], [7, 911], [13, 907], [3, 919], [5, 919], [7, 919], [17, 911], [11, 919], [3, 929], [5, 929], [7, 929], [19, 919], [3, 937], [5, 937], [3, 941], [5, 941], [7, 941], [3, 947], [5, 947]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 452 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[7, 947], [3, 953], [5, 953], [7, 953], [43, 919], [11, 953], [13, 953], [31, 937], [3, 967], [5, 967], [3, 971], [5, 971], [7, 971], [3, 977], [5, 977], [7, 977], [3, 983], [5, 983], [7, 983], [73, 919], [3, 991], [5, 991], [7, 991], [3, 997], [5, 997]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 477 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[7, 997], [23, 983], [11, 997], [13, 997], [3, 1009], [5, 1009], [3, 1013], [5, 1013], [7, 1013], [3, 1019], [3, 1021], [5, 1021], [7, 1021], [11, 1019], [11, 1021], [3, 1031], [3, 1033], [5, 1033], [7, 1033], [3, 1039], [5, 1039], [7, 1039], [17, 1031], [11, 1039], [3, 1049]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 502 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[3, 1051], [5, 1051], [7, 1051], [11, 1049], [11, 1051], [3, 1061], [3, 1063], [5, 1063], [7, 1063], [3, 1069], [5, 1069], [7, 1069], [17, 1061], [11, 1069], [13, 1069], [23, 1061], [17, 1069], [19, 1069], [3, 1087], [5, 1087], [3, 1091], [3, 1093], [5, 1093], [3, 1097], [5, 1097]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 527 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[7, 1097], [3, 1103], [5, 1103], [7, 1103], [3, 1109], [5, 1109], [7, 1109], [31, 1087], [3, 1117], [5, 1117], [7, 1117], [3, 1123], [5, 1123], [7, 1123], [3, 1129], [5, 1129], [7, 1129], [29, 1109], [11, 1129], [13, 1129], [41, 1103], [17, 1129], [19, 1129], [41, 1109], [23, 1129]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 552 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[3, 1151], [3, 1153], [5, 1153], [7, 1153], [11, 1151], [11, 1153], [3, 1163], [5, 1163], [7, 1163], [19, 1153], [3, 1171], [5, 1171], [7, 1171], [17, 1163], [11, 1171], [3, 1181], [5, 1181], [7, 1181], [3, 1187], [5, 1187], [7, 1187], [3, 1193], [5, 1193], [7, 1193], [31, 1171]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 577 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[3, 1201], [5, 1201], [7, 1201], [17, 1193], [11, 1201], [13, 1201], [3, 1213], [5, 1213], [3, 1217], [5, 1217], [7, 1217], [3, 1223], [5, 1223], [7, 1223], [3, 1229], [3, 1231], [5, 1231], [7, 1231], [3, 1237], [5, 1237], [7, 1237], [17, 1229], [11, 1237], [13, 1237], [3, 1249]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 602 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[5, 1249], [7, 1249], [29, 1229], [11, 1249], [3, 1259], [5, 1259], [7, 1259], [19, 1249], [11, 1259], [13, 1259], [37, 1237], [17, 1259], [19, 1259], [3, 1277], [3, 1279], [5, 1279], [3, 1283], [5, 1283], [7, 1283], [3, 1289], [3, 1291], [5, 1291], [7, 1291], [3, 1297], [5, 1297]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 627 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[3, 1301], [3, 1303], [5, 1303], [3, 1307], [5, 1307], [7, 1307], [13, 1303], [11, 1307], [13, 1307], [3, 1319], [3, 1321], [5, 1321], [7, 1321], [3, 1327], [5, 1327], [7, 1327], [17, 1319], [11, 1327], [13, 1327], [23, 1319], [17, 1327], [19, 1327], [29, 1319], [23, 1327], [31, 1321]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 652 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[47, 1307], [29, 1327], [31, 1327], [41, 1319], [41, 1321], [3, 1361], [5, 1361], [7, 1361], [3, 1367], [5, 1367], [7, 1367], [3, 1373], [5, 1373], [7, 1373], [61, 1321], [3, 1381], [5, 1381], [7, 1381], [17, 1373], [11, 1381], [13, 1381], [23, 1373], [17, 1381], [19, 1381], [3, 1399]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 677 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[5, 1399], [7, 1399], [41, 1367], [11, 1399], [3, 1409], [5, 1409], [7, 1409], [19, 1399], [11, 1409], [13, 1409], [43, 1381], [3, 1423], [5, 1423], [3, 1427], [3, 1429], [5, 1429], [3, 1433], [5, 1433], [7, 1433], [3, 1439], [5, 1439], [7, 1439], [19, 1429], [3, 1447], [5, 1447]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 702 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[3, 1451], [3, 1453], [5, 1453], [7, 1453], [3, 1459], [5, 1459], [7, 1459], [17, 1451], [11, 1459], [13, 1459], [3, 1471], [5, 1471], [7, 1471], [29, 1451], [11, 1471], [3, 1481], [3, 1483], [5, 1483], [3, 1487], [3, 1489], [5, 1489], [3, 1493], [5, 1493], [7, 1493], [3, 1499]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 727 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[5, 1499], [7, 1499], [19, 1489], [11, 1499], [13, 1499], [3, 1511], [5, 1511], [7, 1511], [31, 1489], [11, 1511], [13, 1511], [3, 1523], [5, 1523], [7, 1523], [43, 1489], [3, 1531], [5, 1531], [7, 1531], [17, 1523], [11, 1531], [13, 1531], [3, 1543], [5, 1543], [7, 1543], [3, 1549]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 752 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[5, 1549], [3, 1553], [5, 1553], [7, 1553], [3, 1559], [5, 1559], [7, 1559], [19, 1549], [3, 1567], [5, 1567], [3, 1571], [5, 1571], [7, 1571], [13, 1567], [3, 1579], [5, 1579], [3, 1583], [5, 1583], [7, 1583], [13, 1579], [11, 1583], [13, 1583], [19, 1579], [3, 1597], [5, 1597]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 777 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[3, 1601], [5, 1601], [7, 1601], [3, 1607], [3, 1609], [5, 1609], [3, 1613], [5, 1613], [7, 1613], [3, 1619], [3, 1621], [5, 1621], [7, 1621], [3, 1627], [5, 1627], [7, 1627], [17, 1619], [11, 1627], [3, 1637], [5, 1637], [7, 1637], [19, 1627], [11, 1637], [13, 1637], [31, 1621]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 802 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[17, 1637], [19, 1637], [31, 1627], [3, 1657], [5, 1657], [7, 1657], [3, 1663], [5, 1663], [3, 1667], [3, 1669], [5, 1669], [7, 1669], [11, 1667], [11, 1669], [13, 1669], [17, 1667], [17, 1669], [19, 1669], [23, 1667], [23, 1669], [31, 1663], [3, 1693], [5, 1693], [3, 1697], [3, 1699]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 827 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[5, 1699], [7, 1699], [11, 1697], [11, 1699], [3, 1709], [5, 1709], [7, 1709], [19, 1699], [11, 1709], [13, 1709], [3, 1721], [3, 1723], [5, 1723], [7, 1723], [11, 1721], [11, 1723], [3, 1733], [5, 1733], [7, 1733], [19, 1723], [3, 1741], [5, 1741], [7, 1741], [3, 1747], [5, 1747]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 852 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[7, 1747], [3, 1753], [5, 1753], [7, 1753], [3, 1759], [5, 1759], [7, 1759], [47, 1721], [11, 1759], [13, 1759], [41, 1733], [17, 1759], [19, 1759], [3, 1777], [5, 1777], [7, 1777], [3, 1783], [5, 1783], [3, 1787], [3, 1789], [5, 1789], [7, 1789], [11, 1787], [11, 1789], [13, 1789]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 877 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[3, 1801], [5, 1801], [7, 1801], [23, 1787], [11, 1801], [3, 1811], [5, 1811], [7, 1811], [19, 1801], [11, 1811], [13, 1811], [3, 1823], [5, 1823], [7, 1823], [31, 1801], [3, 1831], [5, 1831], [7, 1831], [17, 1823], [11, 1831], [13, 1831], [23, 1823], [17, 1831], [3, 1847], [5, 1847]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 902 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[7, 1847], [67, 1789], [11, 1847], [13, 1847], [31, 1831], [3, 1861], [5, 1861], [7, 1861], [3, 1867], [5, 1867], [3, 1871], [3, 1873], [5, 1873], [3, 1877], [3, 1879], [5, 1879], [7, 1879], [11, 1877], [11, 1879], [3, 1889], [5, 1889], [7, 1889], [19, 1879], [11, 1889], [13, 1889]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 927 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[3, 1901], [5, 1901], [7, 1901], [3, 1907], [5, 1907], [7, 1907], [3, 1913], [5, 1913], [7, 1913], [43, 1879], [11, 1913], [13, 1913], [61, 1867], [17, 1913], [19, 1913], [3, 1931], [3, 1933], [5, 1933], [7, 1933], [11, 1931], [11, 1933], [13, 1933], [17, 1931], [17, 1933], [3, 1949]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 952 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[3, 1951], [5, 1951], [7, 1951], [11, 1949], [11, 1951], [13, 1951], [17, 1949], [17, 1951], [19, 1951], [23, 1949], [23, 1951], [3, 1973], [5, 1973], [7, 1973], [3, 1979], [5, 1979], [7, 1979], [37, 1951], [3, 1987], [5, 1987], [7, 1987], [3, 1993], [5, 1993], [3, 1997], [3, 1999]]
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

end OMA.Aoeis_a102084Tab

open OMA.Aoeis_a102084Tab in
theorem OMA.solution : OMA.R_oeis_a102084_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
