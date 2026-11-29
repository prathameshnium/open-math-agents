import OMAReductions.R_oeis_a243956_R1
import Mathlib

-- Step oeis-a243956.R1.H1: hypothesis H1 of reduction oeis-a243956.R1
-- Credit: @prathameshnium. Finite check for 702 ≤ n ≤ 1701.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 10141.

/-! Step oeis-a243956.R1.H1. -/

namespace OMA.Aoeis_a243956Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `102` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 102 2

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
  have hnd := noDiv_sound p 102 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [i, j] => (decide (0 < i) && (decide (0 < j) && (decide (i + j = n) && (isPrimeB (6 * i - 1) && (isPrimeB (6 * i + 1) && (isPrimeB (6 * j - 1) && isPrimeB (6 * j + 1)))))))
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
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i + j = n ∧
        (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
        (6 * j - 1).Prime ∧ (6 * j + 1).Prime := by
  unfold core at h
  split at h
  next i j =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := h
    exact ⟨i, j, a0, a1, a2, isPrimeB_sound _ a3, isPrimeB_sound _ a4, isPrimeB_sound _ a5, isPrimeB_sound _ a6⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 702, …, 1701`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[32, 670], [10, 693], [1, 703], [2, 703], [1, 705], [2, 705], [1, 707], [2, 707], [3, 707], [1, 710], [2, 710], [1, 712], [2, 712], [3, 712], [23, 693], [5, 712], [25, 693], [7, 712], [10, 710], [18, 703], [10, 712], [18, 705], [1, 723], [2, 723], [3, 723]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 702 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[17, 710], [5, 723], [17, 712], [7, 723], [38, 693], [25, 707], [10, 723], [52, 682], [12, 723], [33, 703], [25, 712], [1, 737], [2, 737], [3, 737], [18, 723], [5, 737], [33, 710], [7, 737], [33, 712], [23, 723], [10, 737], [1, 747], [2, 747], [3, 747], [58, 693]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 727 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[5, 747], [30, 723], [1, 753], [2, 753], [3, 753], [10, 747], [5, 753], [1, 758], [2, 758], [3, 758], [25, 737], [5, 758], [17, 747], [7, 758], [138, 628], [30, 737], [10, 758], [32, 737], [12, 758], [18, 753], [25, 747], [70, 703], [1, 773], [2, 773], [1, 775]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 752 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[2, 775], [3, 775], [32, 747], [5, 775], [23, 758], [7, 775], [10, 773], [47, 737], [10, 775], [33, 753], [12, 775], [1, 787], [2, 787], [3, 787], [18, 773], [5, 787], [18, 775], [7, 787], [58, 737], [23, 773], [10, 787], [23, 775], [1, 798], [2, 798], [1, 800]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 777 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[2, 800], [3, 800], [17, 787], [5, 800], [33, 773], [7, 800], [10, 798], [72, 737], [10, 800], [38, 773], [12, 800], [38, 775], [77, 737], [17, 798], [18, 798], [17, 800], [18, 800], [32, 787], [33, 787], [23, 798], [47, 775], [1, 822], [2, 822], [3, 822], [103, 723]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 802 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[5, 822], [30, 798], [1, 828], [2, 828], [3, 828], [10, 822], [5, 828], [12, 822], [7, 828], [1, 835], [2, 835], [1, 837], [2, 837], [3, 837], [138, 703], [5, 837], [45, 798], [7, 837], [10, 835], [18, 828], [10, 837], [95, 753], [12, 837], [52, 798], [1, 850]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 827 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[2, 850], [3, 850], [17, 837], [5, 850], [58, 798], [7, 850], [23, 835], [72, 787], [10, 850], [33, 828], [12, 850], [110, 753], [77, 787], [30, 835], [38, 828], [17, 850], [18, 850], [32, 837], [33, 837], [278, 593], [72, 800], [1, 872], [2, 872], [3, 872], [103, 773]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 852 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[5, 872], [103, 775], [7, 872], [30, 850], [1, 880], [2, 880], [3, 880], [12, 872], [5, 880], [58, 828], [7, 880], [38, 850], [17, 872], [10, 880], [138, 753], [12, 880], [58, 835], [72, 822], [23, 872], [138, 758], [17, 880], [18, 880], [77, 822], [72, 828], [103, 798]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 877 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[30, 872], [23, 880], [1, 903], [2, 903], [3, 903], [70, 837], [1, 907], [2, 907], [3, 907], [138, 773], [5, 907], [10, 903], [1, 913], [2, 913], [3, 913], [10, 907], [1, 917], [2, 917], [3, 917], [1, 920], [2, 920], [3, 920], [7, 917], [5, 920], [23, 903]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 902 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[7, 920], [25, 903], [12, 917], [10, 920], [18, 913], [12, 920], [30, 903], [17, 917], [18, 917], [23, 913], [17, 920], [18, 920], [32, 907], [23, 917], [1, 940], [2, 940], [1, 942], [1, 943], [2, 943], [3, 943], [5, 942], [5, 943], [7, 942], [7, 943], [38, 913]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 927 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[10, 942], [10, 943], [12, 942], [12, 943], [268, 688], [17, 940], [1, 957], [2, 957], [3, 957], [18, 943], [5, 957], [23, 940], [7, 957], [23, 942], [23, 943], [10, 957], [25, 943], [12, 957], [30, 940], [58, 913], [30, 942], [30, 943], [17, 957], [18, 957], [1, 975]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 952 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[2, 975], [3, 975], [1, 978], [2, 978], [1, 980], [2, 980], [3, 980], [77, 907], [5, 980], [213, 773], [7, 980], [10, 978], [32, 957], [10, 980], [238, 753], [12, 980], [18, 975], [52, 942], [17, 978], [18, 978], [17, 980], [18, 980], [177, 822], [25, 975], [23, 978]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 977 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[45, 957], [23, 980], [47, 957], [25, 980], [103, 903], [32, 975], [30, 978], [52, 957], [30, 980], [33, 978], [32, 980], [33, 980], [72, 942], [40, 975], [1, 1015], [2, 1015], [3, 1015], [77, 942], [5, 1015], [248, 773], [7, 1015], [1, 1022], [2, 1022], [3, 1022], [268, 758]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 1002 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[5, 1022], [270, 758], [7, 1022], [52, 978], [278, 753], [10, 1022], [18, 1015], [1, 1033], [2, 1033], [3, 1033], [95, 942], [5, 1033], [17, 1022], [7, 1033], [138, 903], [100, 942], [10, 1033], [87, 957], [12, 1033], [1, 1045], [2, 1045], [3, 1045], [107, 942], [5, 1045], [1, 1050]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 1027 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[2, 1050], [3, 1050], [32, 1022], [5, 1050], [23, 1033], [7, 1050], [25, 1033], [312, 747], [10, 1050], [1, 1060], [2, 1060], [3, 1060], [107, 957], [5, 1060], [33, 1033], [7, 1060], [18, 1050], [47, 1022], [10, 1060], [38, 1033], [12, 1060], [23, 1050], [52, 1022], [25, 1050], [1, 1075]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 1052 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[2, 1075], [3, 1075], [137, 942], [5, 1075], [103, 978], [7, 1075], [23, 1060], [177, 907], [10, 1075], [143, 943], [12, 1075], [38, 1050], [147, 942], [30, 1060], [58, 1033], [17, 1075], [1, 1092], [2, 1092], [3, 1092], [1, 1095], [2, 1095], [3, 1095], [7, 1092], [5, 1095], [348, 753]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 1077 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[7, 1095], [58, 1045], [12, 1092], [10, 1095], [278, 828], [12, 1095], [33, 1075], [17, 1092], [18, 1092], [1, 1110], [2, 1110], [3, 1110], [172, 942], [5, 1110], [1, 1115], [2, 1115], [1, 1117], [2, 1117], [3, 1117], [143, 978], [5, 1117], [143, 980], [7, 1117], [10, 1115], [213, 913]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 1102 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[10, 1117], [1, 1127], [2, 1127], [3, 1127], [1, 1130], [2, 1130], [1, 1132], [2, 1132], [3, 1132], [103, 1033], [5, 1132], [23, 1115], [1, 1138], [2, 1138], [3, 1138], [10, 1132], [5, 1138], [12, 1132], [7, 1138], [1, 1145], [2, 1145], [3, 1145], [17, 1132], [5, 1145], [238, 913]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 1127 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[7, 1145], [23, 1130], [247, 907], [10, 1145], [18, 1138], [12, 1145], [143, 1015], [1, 1158], [2, 1158], [1, 1160], [2, 1160], [3, 1160], [32, 1132], [5, 1160], [338, 828], [7, 1160], [10, 1158], [52, 1117], [10, 1160], [33, 1138], [12, 1160], [58, 1115], [47, 1127], [17, 1158], [18, 1158]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 1152 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[17, 1160], [18, 1160], [47, 1132], [70, 1110], [23, 1158], [52, 1130], [23, 1160], [52, 1132], [25, 1160], [283, 903], [70, 1117], [30, 1158], [1, 1188], [2, 1188], [3, 1188], [32, 1160], [5, 1188], [77, 1117], [7, 1188], [38, 1158], [52, 1145], [10, 1188], [72, 1127], [12, 1188], [298, 903]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 1177 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[70, 1132], [1, 1202], [2, 1202], [3, 1202], [18, 1188], [5, 1202], [70, 1138], [7, 1202], [52, 1158], [23, 1188], [10, 1202], [25, 1188], [12, 1202], [70, 1145], [58, 1158], [72, 1145], [30, 1188], [1, 1218], [2, 1218], [3, 1218], [77, 1145], [1, 1222], [2, 1222], [3, 1222], [1, 1225]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 1202 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[2, 1225], [3, 1225], [7, 1222], [5, 1225], [528, 703], [7, 1225], [45, 1188], [12, 1222], [10, 1225], [18, 1218], [12, 1225], [100, 1138], [17, 1222], [18, 1222], [23, 1218], [17, 1225], [18, 1225], [1, 1243], [2, 1243], [3, 1243], [25, 1222], [5, 1243], [1, 1248], [2, 1248], [3, 1248]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 1227 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[30, 1222], [5, 1248], [32, 1222], [7, 1248], [38, 1218], [32, 1225], [10, 1248], [1, 1258], [2, 1258], [1, 1260], [2, 1260], [3, 1260], [137, 1127], [5, 1260], [1, 1265], [2, 1265], [3, 1265], [47, 1222], [5, 1265], [23, 1248], [7, 1265], [25, 1248], [52, 1222], [10, 1265], [18, 1258]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 1252 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[12, 1265], [18, 1260], [77, 1202], [32, 1248], [23, 1258], [17, 1265], [18, 1265], [192, 1092], [25, 1260], [38, 1248], [170, 1117], [23, 1265], [87, 1202], [25, 1265], [33, 1258], [32, 1260], [33, 1260], [1, 1293], [2, 1293], [3, 1293], [32, 1265], [5, 1293], [77, 1222], [7, 1293], [58, 1243]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 1277 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[77, 1225], [10, 1293], [172, 1132], [12, 1293], [58, 1248], [47, 1260], [170, 1138], [87, 1222], [17, 1293], [18, 1293], [47, 1265], [70, 1243], [1, 1313], [2, 1313], [3, 1313], [52, 1265], [5, 1313], [192, 1127], [7, 1313], [103, 1218], [100, 1222], [10, 1313], [192, 1132], [12, 1313], [1, 1325]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 1302 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[2, 1325], [3, 1325], [107, 1222], [5, 1325], [18, 1313], [7, 1325], [40, 1293], [217, 1117], [10, 1325], [1, 1335], [2, 1335], [3, 1335], [137, 1202], [5, 1335], [543, 798], [7, 1335], [18, 1325], [217, 1127], [10, 1335], [33, 1313], [12, 1335], [23, 1325], [1, 1348], [2, 1348], [3, 1348]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 1327 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[17, 1335], [5, 1348], [397, 957], [7, 1348], [138, 1218], [32, 1325], [10, 1348], [137, 1222], [12, 1348], [103, 1258], [137, 1225], [38, 1325], [247, 1117], [17, 1348], [18, 1348], [32, 1335], [33, 1335], [147, 1222], [45, 1325], [1, 1370], [2, 1370], [1, 1372], [2, 1372], [3, 1372], [238, 1138]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 1352 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[5, 1372], [30, 1348], [7, 1372], [10, 1370], [33, 1348], [10, 1372], [1, 1382], [2, 1382], [3, 1382], [38, 1348], [5, 1382], [18, 1370], [7, 1382], [18, 1372], [143, 1248], [10, 1382], [23, 1370], [12, 1382], [23, 1372], [103, 1293], [25, 1372], [138, 1260], [1, 1398], [2, 1398], [3, 1398]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 1377 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[30, 1372], [5, 1398], [32, 1372], [7, 1398], [1, 1405], [2, 1405], [3, 1405], [452, 957], [5, 1405], [378, 1033], [7, 1405], [100, 1313], [32, 1382], [10, 1405], [18, 1398], [12, 1405], [70, 1348], [47, 1372], [38, 1382], [23, 1398], [17, 1405], [18, 1405], [1, 1423], [2, 1423], [3, 1423]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 1402 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[45, 1382], [5, 1423], [47, 1382], [7, 1423], [33, 1398], [107, 1325], [10, 1423], [1, 1433], [2, 1433], [3, 1433], [32, 1405], [5, 1433], [1, 1438], [2, 1438], [3, 1438], [70, 1372], [5, 1438], [72, 1372], [7, 1438], [23, 1423], [77, 1370], [10, 1438], [77, 1372], [12, 1438], [18, 1433]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 1427 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[47, 1405], [30, 1423], [72, 1382], [17, 1438], [18, 1438], [52, 1405], [25, 1433], [77, 1382], [135, 1325], [23, 1438], [137, 1325], [25, 1438], [242, 1222], [32, 1433], [33, 1433], [95, 1372], [30, 1438], [87, 1382], [32, 1438], [1, 1470], [2, 1470], [3, 1470], [1, 1473], [2, 1473], [3, 1473]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 1452 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[7, 1470], [1, 1477], [2, 1477], [3, 1477], [58, 1423], [5, 1477], [10, 1473], [7, 1477], [12, 1473], [138, 1348], [10, 1477], [18, 1470], [12, 1477], [17, 1473], [18, 1473], [87, 1405], [23, 1470], [17, 1477], [18, 1477], [1, 1495], [2, 1495], [3, 1495], [542, 957], [5, 1495], [1, 1500]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 1477 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[2, 1500], [1, 1502], [2, 1502], [3, 1502], [33, 1473], [5, 1502], [1, 1507], [2, 1507], [3, 1507], [38, 1473], [5, 1507], [18, 1495], [7, 1507], [38, 1477], [268, 1248], [10, 1507], [18, 1500], [12, 1507], [18, 1502], [278, 1243], [45, 1477], [23, 1500], [17, 1507], [18, 1507], [103, 1423]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 1502 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[25, 1502], [33, 1495], [52, 1477], [23, 1507], [58, 1473], [25, 1507], [33, 1500], [32, 1502], [33, 1502], [103, 1433], [30, 1507], [38, 1500], [32, 1507], [33, 1507], [1, 1540], [2, 1540], [3, 1540], [172, 1372], [5, 1540], [298, 1248], [7, 1540], [1, 1547], [2, 1547], [3, 1547], [238, 1313]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 1527 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[5, 1547], [58, 1495], [7, 1547], [220, 1335], [298, 1258], [10, 1547], [1, 1557], [2, 1557], [3, 1557], [138, 1423], [5, 1557], [23, 1540], [7, 1557], [18, 1547], [143, 1423], [10, 1557], [95, 1473], [12, 1557], [23, 1547], [1, 1570], [2, 1570], [1, 1572], [1, 1573], [2, 1573], [3, 1573]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 1552 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[5, 1572], [1, 1577], [2, 1577], [3, 1577], [143, 1438], [5, 1577], [10, 1573], [7, 1577], [12, 1573], [238, 1348], [10, 1577], [18, 1570], [12, 1577], [17, 1573], [18, 1573], [45, 1547], [23, 1570], [17, 1577], [18, 1577], [23, 1573], [25, 1572], [25, 1573], [52, 1547], [23, 1577], [443, 1158]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 1577 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[25, 1577], [30, 1573], [32, 1572], [32, 1573], [1, 1605], [2, 1605], [3, 1605], [32, 1577], [5, 1605], [38, 1573], [7, 1605], [40, 1573], [1, 1613], [2, 1613], [3, 1613], [12, 1605], [5, 1613], [47, 1572], [7, 1613], [1, 1620], [2, 1620], [3, 1620], [47, 1577], [5, 1620], [278, 1348]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 1602 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[7, 1620], [23, 1605], [1, 1628], [2, 1628], [3, 1628], [12, 1620], [5, 1628], [77, 1557], [7, 1628], [23, 1613], [17, 1620], [10, 1628], [137, 1502], [12, 1628], [348, 1293], [70, 1572], [23, 1620], [1, 1643], [2, 1643], [3, 1643], [70, 1577], [5, 1643], [72, 1577], [7, 1643], [23, 1628]]
theorem len37 : w37.length = 25 := rfl
theorem ok37 : checkList 1627 w37 = true := by decide +kernel

def w38 : List (List ℕ) := [[32, 1620], [10, 1643], [77, 1577], [12, 1643], [1, 1655], [2, 1655], [3, 1655], [87, 1572], [5, 1655], [18, 1643], [7, 1655], [58, 1605], [87, 1577], [10, 1655], [23, 1643], [12, 1655], [25, 1643], [1, 1668], [2, 1668], [3, 1668], [17, 1655], [5, 1668], [1, 1673], [2, 1673], [3, 1673]]
theorem len38 : w38.length = 25 := rfl
theorem ok38 : checkList 1652 w38 = true := by decide +kernel

def w39 : List (List ℕ) := [[72, 1605], [5, 1673], [1, 1678], [2, 1678], [3, 1678], [77, 1605], [1, 1682], [2, 1682], [3, 1682], [18, 1668], [5, 1682], [10, 1678], [7, 1682], [12, 1678], [1, 1690], [2, 1690], [3, 1690], [12, 1682], [5, 1690], [18, 1678], [7, 1690], [25, 1673], [17, 1682], [10, 1690], [23, 1678]]
theorem len39 : w39.length = 25 := rfl
theorem ok39 : checkList 1677 w39 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `702 ≤ n ≤ 1701` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 702 ≤ n) (h2 : n ≤ 1701) : ∃ x, good n x = true := by
  by_cases c0 : n < 727
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 752
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 777
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 802
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 827
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 852
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 877
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 902
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 927
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 952
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 977
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 1002
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 1027
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 1052
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 1077
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 1102
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 1127
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 1152
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 1177
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 1202
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 1227
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 1252
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 1277
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 1302
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 1327
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 1352
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 1377
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 1402
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 1427
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 1452
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 1477
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 1502
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 1527
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 1552
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 1577
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 1602
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 1627
  · exact chunk ok36 len36 (by omega) (by omega)
  by_cases c37 : n < 1652
  · exact chunk ok37 len37 (by omega) (by omega)
  by_cases c38 : n < 1677
  · exact chunk ok38 len38 (by omega) (by omega)
  exact chunk ok39 len39 (by omega) (by omega)

end OMA.Aoeis_a243956Tab

open OMA.Aoeis_a243956Tab in
theorem OMA.solution : OMA.R_oeis_a243956_R1.H1 := by
  intro n hh0 hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
