import R5ZYZoneAppend
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem take_le (n : ℕ) (h : w ≤ z) : w.take n ≤ z.take n := by
  induction n generalizing w z with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => exact pre_le List.nil_prefix
    | cons i v =>
      cases z with
      | nil => exact (h.not_gt (show [] < i :: v from List.Lex.nil)).elim
      | cons j w =>
        rw [List.take_succ_cons,List.take_succ_cons]
        rcases lt_trichotomy i j with f|rfl|f
        · exact le_of_lt (show i :: _ < j :: _ from List.Lex.rel f)
        · exact List.cons_le_cons _ (ih (le_of_not_gt fun y => h.not_gt (List.Lex.cons y)))
        exact (h.not_gt (List.Lex.rel f)).elim

theorem smaller_cover {r : Expr} (h : SupportY.Direct s t r) (l : u.val ≤ r.val) (z : Same (code t) (code u) 3)
    (k : 2 < len u) : ∃ v, Covers u v ∧ v.val ≤ s.val := by
  have b := h.width
  rcases le_or_gt (len r) (len u) with g|g
  · exact ⟨s,⟨by omega,_,⟨h.source,h.slide,h.width,h.start.trans z⟩,l⟩,le_rfl⟩
  let v := Dynamics.take s (len u-1)
  let a := Dynamics.take r (len u)
  have v' : len v = len u-1 := List.length_take.trans (min_eq_left (by change len u-1 ≤ len s;omega))
  have a' : len a = len u := List.length_take.trans (min_eq_left g.le)
  have c : BaseStrong v := by
    rcases (show 2 ≤ len u-1 by omega).eq_or_lt with m|m
    · obtain ⟨_,q⟩ := h.source.thin.start
      left;change s.val.take _ = _;rw [←m,q];rfl
    have strong := h.source.resolve_left (by intro e;rw [len,len,e] at b;simp at b;unfold len at g k;omega)
    exact .inr (strong.take m (by omega))
  refine ⟨v,⟨by omega,a,⟨c,?_,by omega,?_⟩,?_⟩,pre_le (List.take_prefix _ _)⟩
  · rw [v'];unfold v a;rw [code_take,code_take]
    apply ((h.slide.restrict (by omega : len u-1 ≤ len s)).source (take_same _ _)).target (take_same _ _).symm
    intro i y;unfold push;split <;> omega
  · unfold a;rw [code_take];exact ((take_same _ _).restrict k).trans (h.start.trans z)
  change u.val ≤ r.val.take (len u)
  simpa only [len,List.take_length] using take_le (len u) l

theorem anchor_below (p : Permitted w) (a : AnchorY w v) (h : Witness s t z) (q : w ≤ z) :
    v.val ≤ s.val := by
  obtain ⟨d₀,_,u,b,f⟩ := permitted_data p a
  obtain ⟨y,⟨⟨_,r,j,m⟩,_⟩,k⟩ := h.minimum
  have l : u.val ≤ r.val := by
    apply le_trans _ m;rw [h.raw,b];exact List.cons_le_cons _ (List.cons_le_cons _ q)
  have eq : Same (code t) (code u) 3 := by
    obtain ⟨x,g,_⟩ := h.block;obtain ⟨x',i,_⟩ := d₀
    apply code_front (front:=[1,2,4]) (tail:=x) (tail':=x')
    · rw [h.raw,g];rfl
    rw [b,i];rfl
  obtain ⟨x,e,n⟩ := smaller_cover j l eq (input_raw b d₀).strong.wide
  exact ((f.2 _ e).trans n).trans k

theorem anchor_prefix (p : Permitted w) (a : AnchorY w v) (h : Strong s) (q : Relative s)
    (k : Letters s bs) (m : z ∈ bs) (l : w ≤ z) : v.val ≤ s.val := by
  obtain ⟨_,_,f,y⟩ := any_witness h q k m
  exact (anchor_below p a f l).trans (pre_le y)

theorem extend_direct (p : Permitted w) (a : AnchorY w v) (y : best w [1,2] ≤ v.val)
    (l : ∀ c ∈ bs, w ≤ c) (g : Admissible bs) : Admissible (bs ++ [w]) := by
  obtain ⟨m,n,s,j,u,q⟩ := g
  have f := join_letters u m n j
  obtain ⟨z,r⟩ := List.exists_mem_of_ne_nil _ (letters_spec u q f).2
  have bound := anchor_prefix p a u q f r (l _ r)
  obtain ⟨d₀,h,_⟩ := permitted_data p a
  have b : best w v.val < s.val ++ w := by
    rw [best_split h,max_eq_left y]
    apply bound.trans_lt
    obtain ⟨_,rfl,_⟩ := d₀
    exact prefix_strict (List.prefix_append _ _) (by simp)
  obtain ⟨t,b',i,q'⟩ := attach p (.inr u) q (tail_letters u f l d₀) a b
  exact close_code i q' (append_letters u i b' d₀ f l)

theorem extend_max (p : Permitted w) (m : ∀ v, IsGreatest {u | ActualCut w u} v → v ≤ bs)
    (l : ∀ c ∈ bs, w ≤ c) (g : Admissible bs) : Admissible (bs ++ [w]) := by
  obtain ⟨c,y,f⟩ := p
  obtain ⟨t,⟨u,_⟩,_⟩ := member_run y f
  have k : Permitted w := ⟨c,y,f⟩
  obtain ⟨v,a,e⟩ := u
  rcases le_total v.val (best w [1,2]) with z|z
  · obtain ⟨_,q,b⟩ := from_material k a e z
    exact extend k ⟨v,a,e⟩ q (m _ (by rw [cuts k];exact b)) l g
  exact extend_direct k a z l g

end R5ZYZone
