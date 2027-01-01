import R5ZRaisedYCompare
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5ZRaisedY
open R5Z R5ZZoneYRun R5ZYZone
open R5Z.Letter hiding Stop
open R5Z.Outer.Y (initial)
variable {u v w t d e : Word} {xs ys ds es : Blocks}

theorem sorted (f : Pairs xs ds) (a : Sorted xs) : Sorted ds := by
  induction f with
  | nil => exact .nil
  | cons p f ih =>
    obtain ⟨b,c⟩ := List.pairwise_cons.mp a
    refine List.pairwise_cons.mpr ⟨?_,ih c⟩
    intro d m k
    obtain ⟨x,h,q⟩ := Cantor.Table.memberRight f m
    exact b x h (pair_lt p q k)

theorem pairs_strict (f : Pairs xs ds) (g : Pairs ys es) (a : Sevens xs) (b : Sevens ys)
    (k : ds < es) : xs.flatten < ys.flatten := by
  induction f generalizing es ys with
  | nil =>
    cases g with
    | nil => exact (lt_irrefl _ k).elim
    | @cons u _ ys _ _ _ =>
      obtain ⟨_,rfl,_⟩ := b _ List.mem_cons_self;exact List.Lex.nil
  | @cons x d xs ds p f ih =>
    cases g with
    | nil => exact (List.not_lt_nil _ k).elim
    | @cons y e ys es q g =>
      have m : Sevens xs := fun _ z => a _ (.tail _ z)
      have n : Sevens ys := fun _ z => b _ (.tail _ z)
      rw [List.flatten_cons,List.flatten_cons]
      rcases List.cons_lt_cons_iff.mp k with l|⟨rfl,l⟩
      · have z := pair_lt p q l
        obtain ⟨_,rfl,_⟩ := a _ List.mem_cons_self
        obtain ⟨_,rfl,h⟩ := b _ List.mem_cons_self
        exact List.Lex.cons (R5ZTreeY.extend_lt (stop m) h (List.lex_cons_iff.mp z))
      have r := (grid_spec p.1 p.2).2.1.symm.trans (grid_spec q.1 q.2).2.1
      rw [r,R5Z.Thin.lex_left];exact ih g m n l

theorem pairs_order (f : Pairs xs ds) (g : Pairs ys es) (a : Sevens xs) (b : Sevens ys) :
    xs.flatten < ys.flatten ↔ ds < es := by
  refine ⟨fun k => ?_,pairs_strict f g a b⟩
  rcases lt_trichotomy ds es with l|rfl|l
  · exact l
  · rw [←(pairs f).2.1,←(pairs g).2.1] at k;exact (lt_irrefl _ k).elim
  exact (k.not_ge (pairs_strict g f b a l).le).elim

theorem before_cap (a : High initial v) (b : High initial w) (s : Sevens xs)
    (k : Bound v (v ++ xs.flatten) ds) (l : v < w) (es : Blocks) :
    topped v ds < topped w es := by
  have n : w ≠ [] := by rintro rfl;exact List.not_lt_nil _ l
  have r : 4 :: (v ++ xs.flatten) < cap w := List.Lex.cons (separate a b (by decide) (stop s) l)
  have z : cap v < cap w := List.Lex.cons ((hat_lt a b (by decide)).mpr l)
  have g (us : Blocks) : topped v ds < cap w :: us := by
    rw [topped]
    cases ds with
    | nil => split
             · exact List.Lex.nil
             exact List.Lex.rel z
    | cons d ds =>
      split
      · next e => exact List.Lex.rel ((k (.inl e)).trans_lt r)
      rw [addCap];split
      · next e => exact List.Lex.rel ((k (.inr e)).trans_lt r)
      exact List.Lex.rel z
  conv => rhs;rw [topped,if_neg n]
  cases es with
  | nil => exact g []
  | cons e es =>
    rw [addCap];split
    · next u => exact (g es).trans (show cap w :: es < e :: es from List.Lex.rel u)
    exact g _

theorem strict (a : High initial v) (b : High initial w) (s : Sevens xs) (r : Sevens ys)
    (f : Pairs xs ds) (g : Pairs ys es) (k : Bound v (v ++ xs.flatten) ds)
    (l : v ++ xs.flatten < w ++ ys.flatten) : topped v ds < topped w es := by
  rcases lt_trichotomy v w with j|rfl|j
  · exact before_cap a b s k j _
  · rw [R5Z.Thin.lex_left] at l
    have y := (pairs_order f g s r).mp l
    rw [topped,topped];split
    · exact y
    exact addCap_strict _ y
  exact (l.not_ge (R5ZTreeY.extend_lt (stop r) a.1 j).le).elim

structure Frame (t v : Word) (xs ds : Blocks) : Prop where
  cut : cut7 t = (v,xs)
  high : High initial v
  seven : Sevens xs
  eq : t = v ++ xs.flatten
  paired : Pairs xs ds
  bound : Bound v t ds

theorem Frame.exec (a : Frame t v xs ds) : raisedLetters (base t) = some (topped v ds) ∧
    raisedRestore (topped v ds) = base t := by
  refine ⟨letters a.cut a.paired,?_⟩
  rw [a.eq];exact restore a.high a.seven a.paired (a.eq ▸ a.bound)

theorem Frame.order (a : Frame t v xs ds) (b : Frame u w ys es) :
    topped v ds < topped w es ↔ base t < base u := by
  rw [base,base,R5Z.Thin.lex_left]
  have ab : t < u → topped v ds < topped w es := by
    rw [a.eq,b.eq];exact strict a.high b.high a.seven b.seven a.paired b.paired (a.eq ▸ a.bound)
  refine ⟨fun l => ?_,ab⟩
  rcases lt_trichotomy t u with j|rfl|j
  · exact j
  · exact l.ne.elim (Option.some.inj (a.exec.1.symm.trans b.exec.1))
  rw [a.eq,b.eq] at j
  exact (l.not_ge (strict b.high a.high b.seven a.seven b.paired a.paired (b.eq ▸ b.bound) j).le).elim

theorem Frame.sorted (a : Frame t v xs ds) (k : Sorted xs) : Sorted (topped v ds) := by
  rw [topped];split
  · exact R5ZRaisedY.sorted a.paired k
  exact addCap_sorted _ (R5ZRaisedY.sorted a.paired k)

theorem member (m : e ∈ topped v ds) : e ∈ ds ∨ v ≠ [] ∧ e = cap v := by
  rw [topped] at m;split at m
  · exact .inl m
  next n =>
    cases ds with
    | nil => exact .inr ⟨n,List.mem_singleton.mp m⟩
    | cons d ds =>
      rw [addCap] at m;split at m
      · exact .inl m
      exact (List.mem_cons.mp m).elim (fun e => .inr ⟨n,e⟩) Or.inl

def NeedCap (v : Word) (ds : Blocks) := v ≠ [] ∧ cap v ∉ ds ∧ cap v ∈ topped v ds

theorem Frame.native (a : Frame t v xs ds) (h : NeedCap v ds → Internal (4 :: v)) :
    ∀ e ∈ topped v ds, R5ZYFirst.Native e := by
  intro e m
  rcases member m with y|⟨n,rfl⟩
  · exact (pairs a.paired).2.2.2.1 e y
  by_cases g : cap v ∈ ds
  · exact (pairs a.paired).2.2.2.1 _ g
  have i := h ⟨n,g,m⟩
  exact (native_cap (t:=[]) (by rwa [List.append_nil]) a.high).2

theorem Frame.empty (a : Frame t v xs ds) : topped v ds = [] ↔ t = [] := by
  constructor
  · intro e
    have z := a.exec.2;rw [e] at z
    exact List.append_cancel_left (as:=anchor) (bs:=t) (cs:=[]) z.symm
  rintro rfl
  exact (Option.some.inj (show some [] = some (topped v ds) from a.exec.1)).symm
end R5ZRaisedY
