import OMAReductions.R_OeisA218585_conjecture_2_R1
import Mathlib

-- Step OeisA218585.conjecture_2.R1.H1: hypothesis H1 of reduction OeisA218585.conjecture_2.R1
-- Credit: @prathameshnium. Finite check for 13 ≤ n ≤ 951.
-- A witness is listed for each n; the Lean kernel checks every one (decide +kernel) with a verified
-- trial-division primality test, so no entry is trusted. Largest number tested: 708559.

/-! Step OeisA218585.conjecture_2.R1.H1. -/

namespace OMA.AOeisA218585_conjecture_2Tab

/-- `noDiv p f d = true`: no `m` with `d ≤ m`, `m * m ≤ p` divides `p` (checked with fuel `f`). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt p (d * d) then true else if Nat.beq (p % d) 0 then false else noDiv p f (d + 1)

/-- Trial-division primality test with a fixed divisor budget `843` (enough for every number checked here;
a budget that ran out would make the check fail, never pass). -/
def isPrimeB (p : ℕ) : Bool := Nat.ble 2 p && noDiv p 843 2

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
  have hnd := noDiv_sound p 843 2 h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hp1
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  exact hnd p.minFac hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd p)

/-- The condition to certify for `n` with witness list `w`. -/
def core (n : ℕ) : List ℕ → Bool
  | [x] => (decide (0 < x) && (decide (3 * x < n) && isPrimeB (n * x + (n - x) ^ 2)))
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
    ∃ x : ℕ, 0 < x ∧ 3 * x < n ∧ Nat.Prime (n * x + (n - x) ^ 2) := by
  unfold core at h
  split at h
  next x =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨a0, a1, a2⟩ := h
    exact ⟨x, a0, a1, isPrimeB_sound _ a2⟩
  next => exact absurd h Bool.false_ne_true



/-! One witness for each `n = 13, …, 951`, in chunks of 25 so each kernel check stays small. -/
def w0 : List (List ℕ) := [[3], [3], [4], [1], [5], [1], [6], [3], [4], [7], [5], [7], [7], [5], [8], [9], [9], [7], [10], [3], [10], [7], [9], [11], [12]]
theorem len0 : w0.length = 25 := rfl
theorem ok0 : checkList 13 w0 = true := by decide +kernel

def w1 : List (List ℕ) := [[5], [11], [13], [6], [11], [13], [9], [13], [9], [14], [7], [16], [9], [14], [7], [15], [17], [7], [17], [16], [15], [17], [11], [16], [17]]
theorem len1 : w1.length = 25 := rfl
theorem ok1 : checkList 38 w1 = true := by decide +kernel

def w2 : List (List ℕ) := [[20], [15], [21], [19], [22], [21], [22], [19], [20], [23], [24], [21], [19], [21], [24], [25], [22], [11], [23], [21], [26], [25], [27], [11], [20]]
theorem len2 : w2.length = 25 := rfl
theorem ok2 : checkList 63 w2 = true := by decide +kernel

def w3 : List (List ℕ) := [[21], [27], [1], [30], [29], [29], [31], [24], [23], [28], [29], [25], [33], [32], [29], [34], [29], [32], [27], [35], [35], [31], [27], [35], [37]]
theorem len3 : w3.length = 25 := rfl
theorem ok3 : checkList 88 w3 = true := by decide +kernel

def w4 : List (List ℕ) := [[35], [29], [28], [23], [38], [33], [38], [37], [39], [35], [35], [37], [36], [41], [39], [33], [41], [43], [38], [43], [36], [41], [44], [45], [45]]
theorem len4 : w4.length = 25 := rfl
theorem ok4 : checkList 113 w4 = true := by decide +kernel

def w5 : List (List ℕ) := [[37], [45], [41], [46], [43], [47], [35], [48], [41], [46], [49], [44], [49], [46], [47], [49], [39], [44], [47], [48], [51], [52], [49], [47], [49]]
theorem len5 : w5.length = 25 := rfl
theorem ok5 : checkList 138 w5 = true := by decide +kernel

def w6 : List (List ℕ) := [[51], [53], [46], [45], [54], [53], [55], [53], [55], [57], [48], [49], [57], [39], [50], [55], [57], [59], [57], [59], [55], [51], [47], [59], [61]]
theorem len6 : w6.length = 25 := rfl
theorem ok6 : checkList 163 w6 = true := by decide +kernel

def w7 : List (List ℕ) := [[59], [62], [63], [60], [59], [63], [63], [64], [61], [63], [65], [63], [57], [55], [61], [62], [53], [67], [63], [67], [63], [63], [67], [70], [57]]
theorem len7 : w7.length = 25 := rfl
theorem ok7 : checkList 188 w7 = true := by decide +kernel

def w8 : List (List ℕ) := [[68], [57], [69], [61], [69], [71], [68], [67], [72], [65], [70], [71], [74], [67], [75], [65], [76], [71], [67], [69], [72], [77], [78], [63], [76]]
theorem len8 : w8.length = 25 := rfl
theorem ok8 : checkList 213 w8 = true := by decide +kernel

def w9 : List (List ℕ) := [[69], [78], [61], [76], [65], [79], [75], [72], [71], [81], [81], [80], [79], [83], [83], [81], [81], [82], [85], [84], [85], [85], [81], [85], [87]]
theorem len9 : w9.length = 25 := rfl
theorem ok9 : checkList 238 w9 = true := by decide +kernel

def w10 : List (List ℕ) := [[87], [83], [84], [75], [85], [85], [87], [71], [82], [89], [89], [85], [84], [91], [73], [83], [92], [87], [86], [91], [94], [77], [89], [87], [93]]
theorem len10 : w10.length = 25 := rfl
theorem ok10 : checkList 263 w10 = true := by decide +kernel

def w11 : List (List ℕ) := [[95], [93], [83], [92], [91], [90], [95], [97], [95], [95], [93], [87], [97], [100], [81], [98], [97], [101], [101], [90], [93], [86], [103], [102], [85]]
theorem len11 : w11.length = 25 := rfl
theorem ok11 : checkList 288 w11 = true := by decide +kernel

def w12 : List (List ℕ) := [[97], [89], [101], [85], [105], [103], [102], [87], [106], [93], [105], [95], [108], [105], [107], [99], [102], [109], [109], [105], [100], [105], [101], [103], [106]]
theorem len12 : w12.length = 25 := rfl
theorem ok12 : checkList 313 w12 = true := by decide +kernel

def w13 : List (List ℕ) := [[107], [104], [91], [107], [103], [109], [113], [113], [115], [113], [115], [112], [111], [109], [103], [117], [107], [117], [117], [113], [111], [116], [109], [115], [111]]
theorem len13 : w13.length = 25 := rfl
theorem ok13 : checkList 338 w13 = true := by decide +kernel

def w14 : List (List ℕ) := [[118], [121], [119], [121], [112], [101], [119], [97], [123], [121], [123], [117], [121], [105], [125], [113], [123], [119], [125], [127], [122], [113], [127], [125], [119]]
theorem len14 : w14.length = 25 := rfl
theorem ok14 : checkList 363 w14 = true := by decide +kernel

def w15 : List (List ℕ) := [[129], [123], [121], [129], [129], [119], [127], [131], [127], [124], [131], [130], [133], [126], [115], [133], [131], [134], [127], [128], [109], [130], [87], [133], [133]]
theorem len15 : w15.length = 25 := rfl
theorem ok15 : checkList 388 w15 = true := by decide +kernel

def w16 : List (List ℕ) := [[137], [137], [138], [131], [128], [135], [120], [139], [133], [135], [140], [135], [131], [127], [139], [135], [142], [139], [143], [139], [141], [143], [137], [141], [143]]
theorem len16 : w16.length = 25 := rfl
theorem ok16 : checkList 413 w16 = true := by decide +kernel

def w17 : List (List ℕ) := [[137], [145], [117], [145], [139], [138], [133], [144], [125], [148], [135], [149], [131], [144], [149], [146], [141], [146], [151], [148], [123], [151], [147], [153], [149]]
theorem len17 : w17.length = 25 := rfl
theorem ok17 : checkList 438 w17 = true := by decide +kernel

def w18 : List (List ℕ) := [[154], [147], [154], [151], [153], [155], [145], [153], [154], [153], [149], [157], [157], [135], [158], [159], [159], [157], [160], [155], [160], [151], [152], [161], [157]]
theorem len18 : w18.length = 25 := rfl
theorem ok18 : checkList 463 w18 = true := by decide +kernel

def w19 : List (List ℕ) := [[159], [160], [163], [161], [163], [157], [155], [163], [147], [165], [155], [166], [159], [164], [147], [162], [155], [168], [137], [166], [163], [159], [169], [169], [161]]
theorem len19 : w19.length = 25 := rfl
theorem ok19 : checkList 488 w19 = true := by decide +kernel

def w20 : List (List ℕ) := [[170], [157], [164], [167], [168], [167], [170], [163], [165], [169], [171], [171], [173], [165], [162], [173], [172], [167], [169], [177], [177], [163], [178], [177], [178]]
theorem len20 : w20.length = 25 := rfl
theorem ok20 : checkList 513 w20 = true := by decide +kernel

def w21 : List (List ℕ) := [[175], [174], [169], [172], [165], [179], [181], [176], [181], [181], [161], [179], [177], [173], [175], [183], [183], [182], [181], [185], [175], [183], [143], [181], [187]]
theorem len21 : w21.length = 25 := rfl
theorem ok21 : checkList 538 w21 = true := by decide +kernel

def w22 : List (List ℕ) := [[173], [179], [181], [185], [181], [189], [189], [181], [190], [185], [187], [187], [191], [191], [192], [185], [185], [189], [191], [193], [193], [189], [191], [187], [192]]
theorem len22 : w22.length = 25 := rfl
theorem ok22 : checkList 563 w22 = true := by decide +kernel

def w23 : List (List ℕ) := [[179], [193], [159], [196], [193], [194], [197], [198], [195], [196], [189], [197], [187], [190], [179], [200], [201], [188], [199], [199], [201], [199], [193], [203], [193]]
theorem len23 : w23.length = 25 := rfl
theorem ok23 : checkList 588 w23 = true := by decide +kernel

def w24 : List (List ℕ) := [[198], [201], [202], [205], [204], [191], [195], [203], [206], [195], [206], [193], [208], [207], [193], [205], [192], [187], [205], [191], [209], [211], [206], [187], [211]]
theorem len24 : w24.length = 25 := rfl
theorem ok24 : checkList 613 w24 = true := by decide +kernel

def w25 : List (List ℕ) := [[207], [212], [189], [204], [191], [210], [201], [211], [201], [215], [205], [216], [213], [215], [211], [201], [217], [214], [191], [211], [219], [212], [161], [217], [219]]
theorem len25 : w25.length = 25 := rfl
theorem ok25 : checkList 638 w25 = true := by decide +kernel

def w26 : List (List ℕ) := [[209], [217], [206], [209], [217], [221], [221], [199], [222], [223], [223], [221], [223], [225], [222], [223], [223], [219], [212], [201], [227], [217], [223], [221], [217]]
theorem len26 : w26.length = 25 := rfl
theorem ok26 : checkList 663 w26 = true := by decide +kernel

def w27 : List (List ℕ) := [[229], [224], [221], [222], [213], [218], [231], [231], [221], [231], [227], [229], [193], [233], [233], [229], [219], [227], [231], [234], [235], [235], [231], [232], [237]]
theorem len27 : w27.length = 25 := rfl
theorem ok27 : checkList 688 w27 = true := by decide +kernel

def w28 : List (List ℕ) := [[231], [233], [237], [221], [238], [217], [227], [211], [228], [237], [238], [235], [239], [229], [238], [239], [242], [243], [242], [241], [243], [243], [244], [235], [243]]
theorem len28 : w28.length = 25 := rfl
theorem ok28 : checkList 713 w28 = true := by decide +kernel

def w29 : List (List ℕ) := [[245], [246], [233], [244], [247], [240], [221], [244], [239], [247], [229], [246], [247], [246], [209], [247], [243], [248], [233], [252], [249], [248], [249], [248], [239]]
theorem len29 : w29.length = 25 := rfl
theorem ok29 : checkList 738 w29 = true := by decide +kernel

def w30 : List (List ℕ) := [[249], [249], [254], [255], [254], [245], [253], [237], [253], [243], [257], [235], [258], [255], [257], [259], [257], [251], [255], [257], [253], [255], [261], [259], [256]]
theorem len30 : w30.length = 25 := rfl
theorem ok30 : checkList 763 w30 = true := by decide +kernel

def w31 : List (List ℕ) := [[261], [262], [253], [263], [259], [259], [263], [259], [265], [264], [265], [265], [261], [263], [253], [266], [229], [267], [251], [268], [265], [269], [233], [265], [269]]
theorem len31 : w31.length = 25 := rfl
theorem ok31 : checkList 788 w31 = true := by decide +kernel

def w32 : List (List ℕ) := [[263], [235], [266], [253], [271], [257], [269], [261], [264], [263], [273], [269], [272], [271], [273], [275], [271], [273], [275], [267], [276], [277], [261], [269], [277]]
theorem len32 : w32.length = 25 := rfl
theorem ok32 : checkList 813 w32 = true := by decide +kernel

def w33 : List (List ℕ) := [[279], [279], [277], [273], [273], [277], [277], [278], [269], [279], [281], [277], [273], [282], [271], [274], [281], [281], [285], [284], [241], [286], [251], [284], [273]]
theorem len33 : w33.length = 25 := rfl
theorem ok33 : checkList 838 w33 = true := by decide +kernel

def w34 : List (List ℕ) := [[282], [263], [283], [287], [278], [285], [288], [287], [283], [287], [290], [283], [288], [287], [282], [287], [290], [279], [285], [293], [291], [285], [272], [295], [293]]
theorem len34 : w34.length = 25 := rfl
theorem ok34 : checkList 863 w34 = true := by decide +kernel

def w35 : List (List ℕ) := [[295], [292], [291], [296], [291], [297], [289], [294], [291], [296], [291], [299], [283], [285], [299], [298], [237], [299], [293], [298], [299], [301], [297], [302], [289]]
theorem len35 : w35.length = 25 := rfl
theorem ok35 : checkList 888 w35 = true := by decide +kernel

def w36 : List (List ℕ) := [[304], [281], [304], [301], [305], [265], [294], [293], [301], [303], [306], [307], [301], [287], [308], [309], [285], [307], [309], [303], [305], [307], [311], [301], [307]]
theorem len36 : w36.length = 25 := rfl
theorem ok36 : checkList 913 w36 = true := by decide +kernel

def w37 : List (List ℕ) := [[299], [310], [309], [312], [305], [313], [311], [292], [309], [315], [311], [316], [297], [308]]
theorem len37 : w37.length = 14 := rfl
theorem ok37 : checkList 938 w37 = true := by decide +kernel

theorem chunk {l : List (List ℕ)} {s L n : ℕ} (hok : checkList s l = true) (hlen : l.length = L)
    (h1 : s ≤ n) (h2 : n < s + L) : ∃ x, good n x = true := by
  obtain ⟨x, hx⟩ := checkList_sound l s hok (n - s) (by omega)
  exact ⟨x, by rwa [show s + (n - s) = n by omega] at hx⟩

/-- Every `n` with `13 ≤ n ≤ 951` has a checked witness. -/
theorem cover (n : ℕ) (h1 : 13 ≤ n) (h2 : n ≤ 951) : ∃ x, good n x = true := by
  by_cases c0 : n < 38
  · exact chunk ok0 len0 (by omega) (by omega)
  by_cases c1 : n < 63
  · exact chunk ok1 len1 (by omega) (by omega)
  by_cases c2 : n < 88
  · exact chunk ok2 len2 (by omega) (by omega)
  by_cases c3 : n < 113
  · exact chunk ok3 len3 (by omega) (by omega)
  by_cases c4 : n < 138
  · exact chunk ok4 len4 (by omega) (by omega)
  by_cases c5 : n < 163
  · exact chunk ok5 len5 (by omega) (by omega)
  by_cases c6 : n < 188
  · exact chunk ok6 len6 (by omega) (by omega)
  by_cases c7 : n < 213
  · exact chunk ok7 len7 (by omega) (by omega)
  by_cases c8 : n < 238
  · exact chunk ok8 len8 (by omega) (by omega)
  by_cases c9 : n < 263
  · exact chunk ok9 len9 (by omega) (by omega)
  by_cases c10 : n < 288
  · exact chunk ok10 len10 (by omega) (by omega)
  by_cases c11 : n < 313
  · exact chunk ok11 len11 (by omega) (by omega)
  by_cases c12 : n < 338
  · exact chunk ok12 len12 (by omega) (by omega)
  by_cases c13 : n < 363
  · exact chunk ok13 len13 (by omega) (by omega)
  by_cases c14 : n < 388
  · exact chunk ok14 len14 (by omega) (by omega)
  by_cases c15 : n < 413
  · exact chunk ok15 len15 (by omega) (by omega)
  by_cases c16 : n < 438
  · exact chunk ok16 len16 (by omega) (by omega)
  by_cases c17 : n < 463
  · exact chunk ok17 len17 (by omega) (by omega)
  by_cases c18 : n < 488
  · exact chunk ok18 len18 (by omega) (by omega)
  by_cases c19 : n < 513
  · exact chunk ok19 len19 (by omega) (by omega)
  by_cases c20 : n < 538
  · exact chunk ok20 len20 (by omega) (by omega)
  by_cases c21 : n < 563
  · exact chunk ok21 len21 (by omega) (by omega)
  by_cases c22 : n < 588
  · exact chunk ok22 len22 (by omega) (by omega)
  by_cases c23 : n < 613
  · exact chunk ok23 len23 (by omega) (by omega)
  by_cases c24 : n < 638
  · exact chunk ok24 len24 (by omega) (by omega)
  by_cases c25 : n < 663
  · exact chunk ok25 len25 (by omega) (by omega)
  by_cases c26 : n < 688
  · exact chunk ok26 len26 (by omega) (by omega)
  by_cases c27 : n < 713
  · exact chunk ok27 len27 (by omega) (by omega)
  by_cases c28 : n < 738
  · exact chunk ok28 len28 (by omega) (by omega)
  by_cases c29 : n < 763
  · exact chunk ok29 len29 (by omega) (by omega)
  by_cases c30 : n < 788
  · exact chunk ok30 len30 (by omega) (by omega)
  by_cases c31 : n < 813
  · exact chunk ok31 len31 (by omega) (by omega)
  by_cases c32 : n < 838
  · exact chunk ok32 len32 (by omega) (by omega)
  by_cases c33 : n < 863
  · exact chunk ok33 len33 (by omega) (by omega)
  by_cases c34 : n < 888
  · exact chunk ok34 len34 (by omega) (by omega)
  by_cases c35 : n < 913
  · exact chunk ok35 len35 (by omega) (by omega)
  by_cases c36 : n < 938
  · exact chunk ok36 len36 (by omega) (by omega)
  exact chunk ok37 len37 (by omega) (by omega)

end OMA.AOeisA218585_conjecture_2Tab

open OMA.AOeisA218585_conjecture_2Tab in
theorem OMA.solution : OMA.R_OeisA218585_conjecture_2_R1.H1 := by
  intro n hn hB
  obtain ⟨w, hw⟩ := cover n (by omega) hB
  exact core_sound n w hw
