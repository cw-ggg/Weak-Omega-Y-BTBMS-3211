import R5SeriesFigureGateBoth

/-! 允许双裸头后缀最后一列是任意正父号的裸单头。 -/
set_option autoImplicit false
set_option maxHeartbeats 990000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank)
open Affine (num)
open All (first erase Bare prior Gap)
open R5PointAnchor (bare)
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open Grid (dbl)
open BTBMS (Forest)
variable {p q t : Data} {K i j N r n : ℕ} {s : List ℕ} {x : Forest}

structure EndY (K i : ℕ) (s : List ℕ) : Prop where
  real : ∃ y : GeneratedExpr, s = y.val.val
  low : R5PointWeak.A (K+4) ≤ s
  high : s < R5PointWeak.A (K+4) ++ [8]
  wide : 3 ≤ i
  len : s.length = i+2+1
  shape : ∀ j, 3 ≤ j → j < i → Gap s (j+2)
  last : ¬ Gap s (i+2)
  bound : 4 ≤ num s (i+2)

structure EndB (K i : ℕ) (x : Forest) : Prop where
  real : ∃ z : Cut, x = z.val.val
  low : (Ord.Jk (K+1)).val.val ≤ x
  high : x < (Ord.V (K+1) 2).val.val
  wide : 3 ≤ i
  len : x.cols.length = i+1
  shape : ∀ j, 3 ≤ j → j < i → ∃ u m, (R4Validity.enc x).columns[j]? = some (dbl u m)
  last : ∃ r, 0 < r ∧ (R4Validity.enc x).columns[i]? = some (bare (r+1))

def End (K i : ℕ) (p : Data) := ∃ r q, Roof K i r q ∧ 0 < r ∧ p = erase q i

theorem End.bare (a : End K i p) : ∃ r, Bare K i r p := by
  obtain ⟨_,_,b,h,rfl⟩ := a;exact ⟨_,b.bare h⟩

theorem End.rank (a : End K i p) : EqualRank p.1 p.2 := by
  obtain ⟨_,b⟩ := a.bare;exact b.matched.rank

theorem End.window (a : End K i p) : Band K p ∧ ∃ r q, Window K i r p q ∧ 0 < r := by
  have u := a.rank
  obtain ⟨r,q,b,h,rfl⟩ := a
  have l := b.length
  have t := b.wide
  have z := (b.bare h).size
  have f : (erase q i).1.take (i+2) = q.1.take (i+2) := by
    rw [erase,List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,min_self]
  have d := All.lesser (by omega : i+2 < (erase q i).1.length) (by omega : i+2 < q.1.length) f
    (by rw [b.floor_digit];have := b.first_num;omega)
  have e : (erase q i).1.take 5 = R5PointWeak.A (K+4) := by
    have v := congrArg (List.take 5) f
    rw [List.take_take,List.take_take,min_eq_left (by omega)] at v
    rw [v]
    exact (All.word b.good).head
  exact ⟨⟨u,e.symm.trans_le (pre_le _ _),d.trans (All.word b.good).ceiling⟩,_,_,
    ⟨b,by rw [flat,if_pos h],d,by omega⟩,h⟩

theorem End.left (a : End K i p) : EndY K i p.1 := by
  obtain ⟨b,r,q,t,h⟩ := a.window
  obtain ⟨_,w⟩ := a.bare
  exact ⟨b.real,b.low,b.high,t.roof.wide,w.size,fun _ l v => (t.earlier b.rank l v).1,
    t.not_gap,(by have := (t.positive h).2.1;omega)⟩

theorem End.right (a : End K i p) : EndB K i p.2 := by
  obtain ⟨b,r,q,t,h⟩ := a.window
  obtain ⟨_,w⟩ := a.bare
  obtain ⟨_,x,_,e,_⟩ := a.rank
  obtain ⟨l,f⟩ := (band_iff b.rank _).mp b
  exact ⟨⟨_,e.symm⟩,l,f,t.roof.wide,(Nest.Floor.wide _).symm.trans w.width,
    fun _ u v => (t.earlier b.rank u v).2,_,h,t.single b.rank h⟩

theorem of_left (a : EndY K i p.1) (e : EqualRank p.1 p.2) : End K i p := by
  have t := a.wide
  have u := a.len
  rcases divide (show Band K p from ⟨e,a.low,a.high⟩) with f|⟨j,r,q,b⟩
  · exact (a.last (All.gap f (by omega) (by have := f.len;omega))).elim
  have h := b.long
  have k : j = i := by
    rcases lt_or_ge j i with l|l
    · exact (b.not_gap (a.shape _ b.roof.wide l)).elim
    omega
  subst j
  have z : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl|g
    · exact (b.zero.not_ge a.bound).elim
    exact g
  have m : p.1 = (erase q i).1 := (List.take_of_length_le u.le).symm.trans (b.positive z).1
  exact ⟨_,_,b.roof,z,Prod.ext m ((e.identify (b.roof.bare z).matched.rank).mp m)⟩

theorem of_right (a : EndB K i p.2) (e : EqualRank p.1 p.2) : End K i p := by
  have u : width p = i+1 := (Nest.Floor.wide p).trans a.len
  obtain ⟨v,h,d⟩ := a.last
  rcases divide ((band_iff e K).mpr ⟨a.low,a.high⟩) with f|⟨j,r,q,b⟩
  · exact (All.no_single f a.wide d).elim
  have w := b.width_gt e
  have k : j = i := by
    rcases lt_or_ge j i with l|l
    · exact (b.bad e (a.shape _ b.roof.wide l)).elim
    omega
  subst j
  change (cols p)[i]? = _ at d
  have z : 0 < r := by
    rcases b.column e with f|⟨_,f⟩ <;> rw [d] at f <;> cases f
    exact h
  have m : p.2 = (erase q i).2 := (All.full p u.le).symm.trans (congrArg Prod.snd (b.floor_eq e z))
  exact ⟨_,_,b.roof,z,Prod.ext ((e.identify (b.roof.bare z).matched.rank).mpr m) m⟩

theorem left_iff (K i : ℕ) (s : List ℕ) : EndY K i s ↔ ∃ x, End K i (s,x) := by
  refine ⟨fun h => ?_,fun ⟨_,a⟩ => a.left⟩
  obtain ⟨y,rfl⟩ := h.real
  exact ⟨(R5WEquality.iso y).val.val,of_left h ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso y).symm⟩⟩

theorem right_iff (K i : ℕ) (x : Forest) : EndB K i x ↔ ∃ s, End K i (s,x) := by
  refine ⟨fun h => ?_,fun ⟨_,a⟩ => a.right⟩
  obtain ⟨z,rfl⟩ := h.real
  obtain ⟨y,rfl⟩ := R5WEquality.iso.surjective z
  exact ⟨y.val.val,of_right h ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso y).symm⟩⟩
end R5Series.Figure.Gate
