import R5ZRaiseHighYIndex
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZRaiseHighY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone R5ZRaiseImageY
open R5Z.Letter hiding Stop
open R5Z.Letter.SupportY (owner)
variable {b : Books} {u v w pre post : Word} {x m n : ℕ} {g : Zones} {ps : List Packet}

/-- 若下一片从 m+1 起，经回装可从 m+2 起，挂点仍为 m。 -/
structure Edge (pre post w : Word) : Prop where
  same : Agree pre post w
  gap : ∀ i ∈ w.head?, ∀ m, 6 ≤ m → m+1 ≤ i → owner pre (m+1) = some m →
    owner post (m+2) = some m ∧ owner pre m ≠ some (m-1)

theorem edge : Edge [1,2,4] [1,2,4] w := by
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  intro i h m k _ z
  have : m ∈ [1,2,4] := List.mem_reverse.mp (List.mem_of_find?_eq_some z)
  simp at this;omega

theorem last_owner (pre : Word) (x n : ℕ) : owner (pre ++ [x]) n =
    if x < n then some x else owner pre n := by by_cases h : x < n <;> simp [owner,h]

theorem Edge.keep (a : Edge pre post (x :: u)) (o : owner pre x = some m) (l : m+2 < x) :
    Edge (pre ++ [x]) (post ++ [x]) v := by
  refine ⟨a.same.keep _,?_⟩
  intro i _ n h _ z
  rw [last_owner] at z
  rw [last_owner,last_owner]
  split at z
  · obtain rfl := Option.some.inj z
    simp only [lt_self_iff_false,if_false,o,if_pos (by omega : x < x+2)]
    simp;omega
  next g =>
    have k : n+1 < x := by
      by_contra! e
      rw [show n+1=x by omega,o] at z;have := Option.some.inj z;omega
    rw [if_neg (by omega : ¬ x < n+2),if_neg (by omega : ¬ x < n)]
    exact a.gap _ rfl n h k.le z

theorem Edge.hole (a : Edge pre post ((m+1) :: u)) (f : Above m ((m+1)::u)) (g : Above m v)
    (s : Stop m w) (k : 6 ≤ m) (o : owner pre (m+1) = some m) :
    Edge (pre ++ (m+1)::u) (post ++ v) w := by
  refine ⟨a.same.hole f g s,?_⟩
  intro i h n l y z
  have b := y.trans (s _ h)
  rw [bypass f b] at z
  have c : n+1 < m := by
    rcases b.eq_or_lt with e|e
    · apply False.elim;apply (a.gap _ rfl _ k le_rfl o).2
      rw [←e];exact z
    exact e
  rw [bypass g c,bypass f (by omega : n ≤ m)]
  exact a.gap _ rfl _ l (by omega) z

theorem expand (a : Legal true pre g) (plain : OnlyLow g) (hi : Above 6 (render g))
    (clear6 : 6 ∉ pre) (p : List.Forall₂ (Good b) ps (values g)) (e : Edge pre post (render g)) :
    Legal true post (update g ps) ∧ Above 6 (render (update g ps)) ∧
    packets (update g ps) = ps ∧ clear (update g ps) (values g) = g ∧
    ∀ n, 6 ≤ n → owner pre n ≠ some (n-1) → Stop n (render g) → Stop n (render (update g ps)) := by
  induction a generalizing post ps with
  | nil => cases p;exact ⟨.nil _,hi,rfl,rfl,fun _ _ _ h => h⟩
  | @keep pre g x m o l _ ih =>
    rw [render_keep] at hi e
    have h := hi _ List.mem_cons_self
    obtain ⟨r,k,t,y,_⟩ := ih (fun _ _ _ u => plain _ _ _ (.tail _ u)) (fun _ m => hi _ (.tail _ m))
      (by simp [clear6,ne_of_lt h]) p (e.keep o l)
    exact ⟨.keep ((e.same _ rfl _ le_rfl).symm.trans o) l r,List.forall_mem_cons.mpr ⟨h,k⟩,t,
      congrArg (List.cons _) y,fun _ _ _ j => j⟩
  | @hole pre g m ds v a o s _ ih =>
    obtain rfl := plain _ _ _ List.mem_cons_self
    change owner pre (m+1) = some m at o
    rw [values_hole] at p
    cases p with
    | @cons pair _ ps _ good p =>
      obtain ⟨xs,w⟩ := pair
      have q := good.1.1.data.2.1
      have z : R5ZZoneYRun.Valid true m xs w := ⟨good.1.1.data.1,by simp,q,
        fun j => mt (empty_iff q m).mp (good.2.2.2 j)⟩
      obtain ⟨t,f⟩ := a.data.2.1
      change emit _ = (m+1)::t at f
      rw [render_hole,f,List.cons_append] at hi e
      have l := hi _ List.mem_cons_self
      have x := a.data.1;rw [f] at x
      have m₀ : 7 ≤ m := by
        have : m ≠ 6 := by rintro rfl;exact clear6 (List.mem_reverse.mp (List.mem_of_find?_eq_some o))
        omega
      have u := e.gap _ rfl _ (by omega) le_rfl o
      have o' : owner post (leading m xs) = some m := by
        unfold leading;split
        · exact (e.same _ rfl _ le_rfl).symm.trans o
        exact u.1
      rw [f] at ih
      obtain ⟨r,k,c,y,j⟩ := ih (fun _ _ _ a => plain _ _ _ (.tail _ a))
        (fun _ h => hi _ (.tail _ (List.mem_append_right _ h)))
        (by simp [clear6,show 6 ∉ (m+1)::t from fun h => by have := x _ h;omega]) p
        (Edge.hole (show Edge pre post ((m+1)::t) from ⟨e.same,e.gap⟩) x z.data.1 s (by omega) o)
      refine ⟨.hole z o' (j _ (by omega) (by rw [bypass x le_rfl];exact u.2) s) r,
        above_append.mpr ⟨fun _ h => (by omega : 6 ≤ m).trans_lt (z.data.1 _ h),k⟩,
        congrArg (List.cons _) c,congrArg (List.cons _) y,?_⟩
      intro n _ u' j'
      rw [render_hole,f,List.cons_append] at j'
      have l' := j' _ rfl
      have r' : m+2 ≤ n := by
        by_contra! a;apply u';rw [show n=m+1 by omega];exact o
      obtain ⟨t',f'⟩ := z.data.2.1
      change Stop n (emit (.hole m xs w) ++ _)
      rw [f',List.cons_append];exact fun i h => (Option.some.inj h).symm.trans_le ((lead_range _ _).2.trans r')
end R5ZRaiseHighY
