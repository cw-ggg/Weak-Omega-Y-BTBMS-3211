import R5ZRenameYTransfer
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRenameY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun
variable {s t : Expr} {r i x m n b j e d k : ℕ} {pre l w z u v : Word} {g : Zones} {ys : Blocks}

theorem one_gap (h : Strong t) (z : 4 ∈ pre) (o : owner pre (m+1) = some m)
    (p : Above m v) (q : Above m l) (stop : R5ZZoneYRun.Stop m (render g))
    (eq : t.val = (fullHead pre ++ (m+1)::l) ++ render g)
    (eq' : s.val = (fullHead pre ++ (m+1)::v) ++ render g)
    (safe : Failure.Local (code s) 2) (high : HighBefore t (2::pre))
    (a : Legal false (fullHead (pre ++ (m+1)::l)) g) (b : values g = []) (f : Above 4 (render g))
    (inside : ∃ y : Expr, y.val = 1 :: 2 :: unbias m l ∧ Relative y) : Failure.Local (code t) 2 := by
  let e := (fullHead pre).length
  have le : 2 ≤ e := by simp [e,fullHead]
  have pos : ∀ i ∈ (pre ++ [m+1]) ++ render g, 4 ≤ i := by
    obtain ⟨l₀,t₀,w⟩ := high_base (.inr h)
    have k : l₀ = (pre ++ (m+1)::l) ++ render g := (List.cons.inj (List.cons.inj (t₀.symm.trans eq)).2).2
    rw [k] at w
    intro i b;apply w; simp at b ⊢;tauto
  obtain ⟨x,y,_⟩ := R5Z.Thin.head_of_high pos
  have y' : x.val = (fullHead pre ++ [m+1]) ++ render g := y
  have source := gap eq' p stop y'
  have target := gap eq q stop y'
  obtain ⟨w,u,r⟩ := inside
  let c := fullHead pre ++ (m+1)::l
  have n : c.length = e+1+l.length := by simp [c,e];omega
  have m₀ : c.length ≤ len t := by rw [len,eq];simp [c]
  let v₀ := Dynamics.take t c.length
  have q₀ : v₀.val = c := by change t.val.take _ = _;rw [eq];exact List.take_left
  have same : Same (code v₀) (code t) c.length := by unfold v₀;rw [code_take];exact take_same _ _
  have thin : Letter.Thin v₀ := (h.take (by omega : 2 < c.length) m₀).toThin
  have foot := (end_piece (z:=[1,2]) thin o q₀ (by decide) q u r).1
  apply transfer source target (code_order _) safe le high
  · intro j a₀ d g i k bit
    have h₀ : j < c.length := by omega
    exact ((foot.fill k a₀ (by rw [code_n,len,q₀];exact h₀)).mp ((same h₀).mpr bit)).1
  · have clear := suffix_clear (clear_of_high h le high) eq q stop
    have ne : ([1,2] ++ (pre ++ (m+1)::l)).length = e+1+l.length := n
    rw [←ne] at clear ⊢
    exact after h a b eq (List.mem_append_left _ z) f clear
  intro i d j l₀ j₀ b₀
  exact piece_safe (z:=[1,2]) h o (by decide) eq q stop l₀ (by change i < c.length;omega) u r b₀

theorem single_walk (h : Strong t) (z : 4 ∈ pre) (g₀ : Legal false (fullHead pre) g)
    (u : (values g).length ≤ 1) (a : Above 4 (render g)) (f : R5ZZoneYRun.Fits g ys)
    (left : s.val = fullHead pre ++ render g) (right : t.val = fullHead pre ++ render (refill g ys))
    (safe : Failure.Local (code s) 2) (high : HighBefore t (2::pre)) : Failure.Local (code t) 2 := by
  induction g generalizing pre ys with
  | nil =>
    have y : s = t := Subtype.ext (left.trans right.symm)
    rwa [←y]
  | cons i g ih =>
    cases g₀ with
    | @keep _ _ x m o b l =>
      have h₁ := strip_one (pre:=2::pre) List.mem_cons_self ((by decide : 2 < 4).trans (a _ List.mem_cons_self)) o
      rw [refill_keep,render_keep] at right
      rw [render_keep] at left
      apply ih (List.mem_append_left [x] z) l u (fun _ k => a _ (.tail _ k)) f _ _ (high.keep h₁ b right)
      · simpa [fullHead] using left
      simpa [fullHead] using right
    | @hole _ _ m ds v b o stop r =>
      obtain rfl := b.plain rfl
      rw [values_hole,List.length_cons] at u
      have empty := List.length_eq_zero_iff.mp (show (values g).length = 0 by omega)
      cases ys with
      | nil => exact False.elim f
      | cons y ys =>
        have legal := (Legal.transfer (u:=fullHead pre) (Legal.hole b o stop r) f (fun _ _ _ _ => rfl)).1
        rw [fits_cons] at f
        have eq : refill g ys = g := by
          have n := f.2.2.length
          rw [empty,List.length_nil] at n
          rw [List.length_eq_zero_iff.mp n.symm,←empty,refill_same]
        change s.val = fullHead pre ++ (lowOut m v ++ render g) at left
        change t.val = fullHead pre ++ (lowOut m y ++ render (refill g ys)) at right
        change Legal false (fullHead pre) (.hole m [] y :: refill g ys) at legal
        rw [eq] at right legal
        obtain ⟨l,e⟩ := start b.point (mt (empty_iff b.point m).mpr (b.live rfl)) m
        obtain ⟨d,k⟩ := start f.1 (f.2.1 rfl) m
        rw [e,←List.append_assoc] at left
        rw [k,←List.append_assoc] at right
        change Above 4 (lowOut m v ++ render g) at a
        rw [above_append,e] at a
        have i := full_owner z (a.1 _ List.mem_cons_self) o
        have p := (low_out b.point m).1
        have q := (low_out f.1 m).1
        rw [e] at p;rw [k] at q
        cases legal with
        | hole _ _ _ j =>
          change Legal false (fullHead (pre ++ lowOut m y)) g at j
          rw [k] at j
          exact one_gap h z i (fun _ y => p _ (.tail _ y)) (fun _ y => q _ (.tail _ y)) stop
            right left safe high j empty a.2 (low_relative f.1 k)

open R5Z.Cantor R5Z.Cantor.Codec
variable {f : Word → Option Word}

theorem single_internal (i : Internal w) (h : (names w).length ≤ 1)
    (k : Increasing Y.score Y.score (Used w f)) (e : rename f w = some u) : Internal u := by
  have shape := (prepared i k e).shape
  obtain ⟨t,y,b⟩ := expr shape
  refine ⟨shape,t,y,?_⟩
  obtain ⟨g,a,r,z⟩ := actual i false
  obtain ⟨ys,v,rfl⟩ := Option.map_eq_some_iff.mp e
  have ff := fits i k v
  change t.val = fullHead (dropBase (render (refill (atHead false w) ys))) at y
  unfold names at h
  rw [a] at y h ff
  change t.val = [1,2,4] ++ render (refill g ys) at y
  obtain ⟨⟨l,p,d⟩,s,j,o⟩ := i
  have m : Above 4 (render g) := by rwa [←(List.cons.inj (p.symm.trans z)).2]
  rw [z] at j
  exact single_walk b (pre:=[4]) List.mem_cons_self r h m ff j y o (four_high y)

theorem single_real (i : RealHead w) (h : (names w).length ≤ 1)
    (k : Increasing Y.score Y.score (Used w f)) (e : rename f w = some u) :
    RealHead u ∧ Permitted u ∧ R5ZYFirst.Native u := by
  have a := single_internal i.1 h k e
  exact ⟨⟨a,head_rename i k e⟩,domain.mpr a,R5ZYFirst.native_iff.mpr a⟩

end R5ZRenameY
