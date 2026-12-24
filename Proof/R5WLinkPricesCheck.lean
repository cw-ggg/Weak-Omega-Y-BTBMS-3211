import R5WLinkPricesStd

/-! 同一可见历史中，逐层核对每一对前缀和原始 retain 删长。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WLinkPrices
open R5WInternal R5WCode R5WHistory R5WChanges OneY.PairPTO.ACA Encodable Denumerable
open BTBMS R4Validity R5WColors
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {n : Nat} (D : Decoder n) {f g h p q : Raw.Func}

def Law (s t k i j : N) := j < count R s t k i ↔
  ¬ Earlier R D (pack R (get R s t) (R.S k) t t) (pack R (get R s i) (R.S j) i t)

def Check (x : N) := ∀ v < len R (index R x),
  let line := get R (index R x) v
  let b := R.left line
  let s := R.right line
  ∀ t < len R s, ¬ t < b → ∀ k < len R (get R s t), ∀ i < t, ¬ i < b →
    ∀ j < len R (get R s i), Law R D s t k i j

theorem law_pr (s : Raw.PR f) (t : Raw.PR g) (k : Raw.PR h) (i : Raw.PR p) (j : Raw.PR q) :
    Raw.PRPred (fun B z => Law B D (f B z) (g B z) (h B z) (p B z) (q B z)) :=
  (j.lt (count_pr s t k i)).iff (earlier_pr D (((get_pr s t).pair k.succ).pair (t.pair t))
    (((get_pr s i).pair j.succ).pair (i.pair t))).neg

theorem check_pr : Raw.PRPred (fun B z => Check B D z) := by
  have u := Raw.PR.id.left
  have z := Raw.PR.id.right
  have line := get_pr (index_pr.comp u) z
  have s := line.right
  have c := get_pr (s.comp u) z
  have a := law_pr D (s.comp u.left.left.left) u.left.left.right u.left.right u.right z
  have d := a.allBound (len_pr (get_pr (s.comp u.left.left) z))
  have w := ((z.lt (line.left.comp u.left.left)).neg.imp d).allBound u.right
  have r := ((z.lt (line.left.comp u)).neg.imp (w.allBound (len_pr c))).allBound (len_pr s)
  refine (r.allBound (len_pr index_pr)).of_iff ?_
  intro M _ _ V B z
  simp only [Check,B.left_pair,B.right_pair]

theorem law_std {s t k i j : Nat} {x y : Col} (l : i ≤ t)
    (a : get StdM s i = encode (col x)) (b : get StdM s t = encode (col y))
    (h : j < len StdM (get StdM s i)) (g : k < len StdM (get StdM s t)) : Law StdM D s t k i j := by
  rw [a,len_col,entries,List.length_map] at h
  rw [b,len_col,entries,List.length_map] at g
  rw [Law,covers_std l n a b h,slots_le,a,b,show StdM.S = Nat.succ from rfl,earlier_iff (letters_std D le_rfl l g h)
    (letters_std D l le_rfl h g),coded_std D _ _ g,coded_std D _ _ h,pad_iff,not_lt]

theorem check_std {E : Forest} : Check StdM D (encode (enc E)) := by
  intro z hz line b s t l h k kl i it hi j jl
  have g : ∃ π p F, Context E π p F ∧ b = p.length ∧ s = lineCode p F := by
    rw [len_std,index_cells,List.length_map] at hz
    obtain ⟨π,p,F,r,y⟩ := realized (List.getElem_mem hz)
    refine ⟨π,p,F,r,?_⟩
    simp only [b,s,line,get_std,index_cells,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem hz,Option.map_some,Option.getD_some,y,ticket]
    exact ⟨StdM.left_pair _ _,StdM.right_pair _ _⟩
  obtain ⟨π,p,F,r,eb,es⟩ := g
  rw [eb] at h hi
  rw [es,stack_length] at l
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
  obtain ⟨w,ew⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
  rw [es,eu] at kl
  rw [es,ew] at jl
  rw [es,eu,ew]
  exact law_std D (by omega) (rowAt r (by omega)) (rowAt r (by omega)) jl kl

def scan : Extra n where
  check B := Check B D
  pr := check_pr D
  std := by
    intro x h
    obtain ⟨E,rfl,_⟩ := R5WColors.descendants h
    exact check_std D

theorem Check.read {x s t b k i j : N} (ok : Check R D x) (seen : Listed R x b s)
    (l : t < len R s) (a : b ≤ t) (g : k < len R (get R s t)) (it : i < t)
    (p : b ≤ i) (h : j < len R (get R s i)) : Law R D s t k i j := by
  obtain ⟨v,m,e⟩ := seen
  have z := ok v m
  simp only [e,R.left_pair,R.right_pair] at z
  exact z t l a.not_gt k g i it p.not_gt j h
end
end R5WLinkPrices
