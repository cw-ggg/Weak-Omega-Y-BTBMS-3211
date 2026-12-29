import R5SeriesFigureDifference

/-! 双头图到原始弱词的差分公式。 -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5Series.Figure.Digit

variable {u i j m K f : ℕ} {x : BTBMS.Forest} {p : Data}

def append (x : BTBMS.Forest) (j : ℕ) (s : List ℕ) : List ℕ :=
  s ++ [(s[j+1]?.getD 0)+jump x j]

def digits (K : ℕ) (x : BTBMS.Forest) : ℕ → List ℕ :=
  Nat.rec (motive:=fun _ => List ℕ) (R5PointWeak.A (K+4)) (fun j s => append x (3+j) s)

def decode (x : BTBMS.Forest) := digits (tierB x) x (x.cols.length-3)

theorem digits_zero (K : ℕ) (x : BTBMS.Forest) : digits K x 0 = R5PointWeak.A (K+4) := rfl

theorem digits_succ (K : ℕ) (x : BTBMS.Forest) (j : ℕ) :
    digits K x (j+1) = append x (3+j) (digits K x j) := rfl

theorem char_header (a : Reach K p) : p.1.take 5 = R5PointWeak.A (K+4) := by
  obtain ⟨y,z,rfl,v⟩ := a.good
  have t : OmegaY.Expansion.Dynamics.take y.val 5 = (R5PointWeak.Seam.entry (K+2)).val := by
    apply OmegaY.Normalization.Scale.code_injective
    rw [OmegaY.Normalization.Scale.code_take];exact v.beginY
  exact (congrArg Subtype.val t).trans (R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2))

theorem read_column (a : Reach K p) (l : 3 ≤ j) (w : j < width p) :
    append p.2 j (p.1.take (j+2)) = p.1.take (j+2+1) := by
  have b := a.good.len
  have h : j+2 < p.1.length := by omega
  have u : j+1 < p.1.length := by omega
  have eq := formula a l w
  rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem u,Option.map_some] at eq
  rw [append,List.getElem?_take_of_lt (by omega : j+1 < j+2),List.getElem?_eq_getElem u,
    List.take_succ_eq_append_getElem h,Option.some.inj eq];rfl

theorem digits_eq (a : Reach K p) (w : 3+i ≤ width p) :
    digits K p.2 i = p.1.take (3+i+2) := by
  induction i with
  | zero => rw [digits_zero];exact (char_header a).symm
  | succ i ih =>
    rw [digits_succ,ih (by omega),read_column a (by omega) (by omega)]
    congr 1

theorem decode_eq (a : Reach K p) : decode p.2 = p.1 := by
  have l := a.good.wide
  have w : p.2.cols.length = width p := by rw [width,cols,R4Validity.columns,List.length_map]
  rw [decode,a.good.tier.2,w,digits_eq a (by omega),Nat.add_sub_of_le l,← a.good.len,List.take_length]

end R5Series.Figure.Digit
