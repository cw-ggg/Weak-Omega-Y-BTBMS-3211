import R5ZStableYUpper
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5Z.Letter hiding Stop High
open R5Z.Letter.SupportY (owner)
open R5Z.Outer.Y (State initial delta advance star hidden)
variable {w u t h d pre v x r z : Word} {g : Zones} {ds es ys xs bs : Blocks} {m n j : ℕ} {s : Tree}

/-- 词尾的观察量。普通片内部所有位置都不触发差二或差三。 -/
def seen (c : State) (t : Word) := (Scan c t,star c t,Above 7 t,t = [])

theorem step_seen {c : State} {x : ℕ} : seen c (x :: t) =
    (delta c x ≠ 2 ∧ Scan (advance c x) t,
     if t = [] then delta c x == 3 else star (advance c x) t,7 < x ∧ Above 7 t,False) := by
  cases t <;> simp [seen,Above,scan_cons]

theorem skip_seen (h : Above m t) (l : 0 < m) :
    Scan ⟨pre.reverse,m⟩ (t ++ v) = Scan ⟨(pre ++ t).reverse,m⟩ v ∧
    star ⟨pre.reverse,m⟩ (t ++ v) = star ⟨(pre ++ t).reverse,m⟩ v := by
  induction t generalizing pre with
  | nil => simp
  | cons x t ih =>
    have k : hidden ⟨pre.reverse,m⟩ x := ⟨l,h _ List.mem_cons_self⟩
    have e : advance ⟨pre.reverse,m⟩ x = ⟨(pre ++ [x]).reverse,m⟩ := by simp [advance,k]
    have z := ih (pre:=pre ++ [x]) (fun _ j => h _ (.tail _ j))
    simp only [List.append_assoc,List.singleton_append] at z
    rw [List.cons_append,scan_cons,e,z.1]
    refine ⟨by simp [delta,k],?_⟩
    cases q : t ++ v with
    | nil => obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp q;simp [delta,k]
    | cons => rw [Outer.Y.star_cons,e,←q,z.2]

theorem low_seen (p : Point v) (z : v ≠ []) (l : 0 < m) (a : owner pre (m+1) = some m)
    (h : ¬ hidden ⟨pre.reverse,j⟩ (m+1)) :
    seen ⟨pre.reverse,j⟩ (lowOut m v ++ t) =
      let c : State := ⟨(pre ++ lowOut m v).reverse,m⟩
      (Scan c t,star c t,7 < m+1 ∧ Above 7 t,False) := by
  obtain ⟨u,e⟩ := R5ZRenameY.start p z m
  have k := (low_out p m).1;rw [e] at k
  have d : delta ⟨pre.reverse,j⟩ (m+1) = 1 := by
    rw [delta,if_neg h];change m+1-Outer.Y.owner (m+1) pre.reverse = 1
    rw [owner_eq a];omega
  have b : advance ⟨pre.reverse,j⟩ (m+1) = ⟨(pre ++ [m+1]).reverse,m⟩ := by
    rw [advance,if_neg h,d];simp
  obtain ⟨f,g⟩ := skip_seen (pre:=pre ++ [m+1]) (t:=u) (v:=t) (fun _ y => k _ (.tail _ y)) l
  simp only [List.append_assoc,List.singleton_append] at f g
  rw [e,List.cons_append,step_seen,b,d,f,g,above_append]
  have r : 7 < m+1 → Above 7 u := fun a _ y => (show 7 ≤ m by omega).trans_lt (k _ (.tail _ y))
  by_cases q : u ++ t = []
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp q;simp [Above]
  simp [q];intro a _;exact r (by omega)

theorem no_kids (a : Legal true pre g) (h : Above 6 (render g))
    (k : ∀ i ∈ (render g).head?, ¬ hidden ⟨pre.reverse,j⟩ i) (s : Scan ⟨pre.reverse,j⟩ (render g)) :
    OnlyLow g := by
  induction a generalizing j with
  | nil => simp [OnlyLow]
  | @keep pre g x m o l _ ih =>
    change m+2 < x at l
    have d : delta ⟨pre.reverse,j⟩ x = x-m := by
      rw [delta,if_neg (k _ rfl)];exact congrArg (x-·) (owner_eq o)
    have b : advance ⟨pre.reverse,j⟩ x = ⟨(pre ++ [x]).reverse,0⟩ := by
      rw [advance,if_neg (k _ rfl),d,if_neg (by omega)];simp
    rw [render_keep,scan_cons,b] at s
    intro _ _ _ y
    exact ih (fun _ z => h _ (.tail _ z)) (by simp [Outer.Y.hidden]) s.2 _ _ _ (by simpa using y)
  | @hole pre g m ds v p o l _ ih =>
    have e : ds = [] := by
      by_contra n
      obtain ⟨t,q⟩ := p.data.2.1
      rw [leading,if_neg n] at q o
      rw [render_hole,q,List.cons_append] at k s
      apply (scan_cons.mp s).1
      rw [delta,if_neg (k _ rfl)]
      change m+2-Outer.Y.owner (m+2) pre.reverse = 2
      rw [owner_eq o];omega
    subst ds
    have nz := mt (empty_iff p.point m).mpr (p.live rfl)
    obtain ⟨u,q⟩ := R5ZRenameY.start p.point nz m
    change Above 6 (lowOut m v ++ render g) at h
    change ∀ i ∈ (lowOut m v ++ render g).head?, _ at k
    rw [q,List.cons_append] at h k
    have := h _ List.mem_cons_self
    have z := congrArg Prod.fst (low_seen (t:=render g) p.point nz (by omega : 0 < m)
      o (j:=j) (k _ rfl))
    have r := ih (fun _ y => h _ (.tail _ (List.mem_append_right u y)))
      (j:=m) (fun _ y h => (l _ y).not_gt h.2) (z.mp s)
    intro _ _ _ y;rcases List.mem_cons.mp y with y|y
    · cases y;rfl
    exact r _ _ _ y

theorem walk_seen {G : Word → Word → Prop} (f : R5ZRenameY.Walk G pre t v)
    (a : Agree pre u t) (l : Above 6 t) (k : ∀ i ∈ t.head?, j = 0 ∨ i ≤ j) :
    seen ⟨pre.reverse,j⟩ t = seen ⟨u.reverse,j⟩ v := by
  induction f generalizing j u with
  | done => rfl
  | @keep pre x m r z o b _ ih =>
    have next := ih (a.keep _) (fun _ y => l _ (.tail _ y)) (j:=0) (by simp)
    have obs (p : Word) (y : owner p x = some m) : delta ⟨p.reverse,j⟩ x = x-m ∧
        advance ⟨p.reverse,j⟩ x = ⟨(p ++ [x]).reverse,0⟩ := by
      have q := k x rfl
      have h : ¬ hidden ⟨p.reverse,j⟩ x := fun ⟨c,d⟩ => by change 0 < j at c;change j < x at d;omega
      have d : delta ⟨p.reverse,j⟩ x = x-m := by rw [delta,if_neg h];exact congrArg (x-·) (owner_eq y)
      exact ⟨d,by rw [advance,if_neg h,d,if_neg (by omega)];simp⟩
    obtain ⟨e,g⟩ := obs pre o
    obtain ⟨y,d⟩ := obs u ((a _ rfl _ le_rfl).symm.trans o)
    simp only [seen,Prod.mk.injEq] at next
    obtain ⟨s,h,i,n⟩ := next
    rw [step_seen,step_seen,e,g,y,d,s,h,i]
    by_cases l : r = []
    · rw [if_pos l,if_pos (n.mp l)]
    rw [if_neg l,if_neg (mt n.mpr l)]
  | @hole pre m x y r z p o sr _ _ ih =>
    obtain ⟨w,e⟩ := R5ZRenameY.start p.left p.live m
    rw [e,List.cons_append] at k a l
    have q := k _ rfl
    have := l _ List.mem_cons_self
    have h (p : Word) : ¬ hidden ⟨p.reverse,j⟩ (m+1) := by simp [Outer.Y.hidden];omega
    have ag := (show Agree pre u ((m+1)::w) from a).hole (by rw [←e];exact (low_out p.left m).1 : Above m _)
      (low_out p.right m).1 sr
    rw [←e] at ag
    have next := ih ag (fun _ b => l _ (.tail _ (List.mem_append_right _ b)))
      (j:=m) (fun _ b => .inr (sr _ b))
    simp only [seen,Prod.mk.injEq] at next
    rw [low_seen p.left p.live (by omega) o (h _),low_seen p.right p.live' (by omega)
      ((a _ rfl _ le_rfl).symm.trans o) (h _)]
    simp only [next.1,next.2.1,next.2.2.1]

theorem keeps (g : Zones) (ys : Blocks) : kept (refill g ys) = kept g := by
  induction g generalizing ys with
  | nil => rfl
  | cons c g ih => cases c with
    | keep => exact congrArg Nat.succ (ih ys)
    | hole => exact ih ys.tail

theorem renamed_rank {f : Word → Option Word} (i : RealHead w)
    (k : Increasing Y.score Y.score (Used w f)) (e : rename f w = some z) :
    RealHead z ∧ visible z = visible w ∧ bit z = bit w ∧ rank z = rank w ∧ stable z = stable w := by
  have rz := (R5ZRenameYFull.real i k e).1
  obtain ⟨ys,p,rfl⟩ := Option.map_eq_some_iff.mp e
  have a := R5ZRenameY.pairs i.1 k (fun _ _ => id) p
  have b := R5ZRenameY.fits i.1 k p
  obtain ⟨g,h,l,rfl⟩ := actual i.1 false
  rw [names,h] at a
  rw [h] at b
  obtain ⟨_,q,y⟩ := i.2
  have u : Above 6 (render g) := (List.cons.inj q).2.symm ▸ y
  have c := walk_seen (R5ZRenameY.walk_legal l a) (u:=anchor) (fun _ _ _ _ => rfl) u (j:=0) (by simp)
  change seen initial (render g) = seen initial (render (refill g ys)) at c
  simp only [seen,Prod.mk.injEq] at c
  obtain ⟨s,r,d,n⟩ := c
  refine ⟨rz,?_⟩
  have j : replace (4 :: render g) ys = 4 :: render (refill g ys) := by
    change dropBase (render (refill (atHead false _) _)) = _;rw [h];rfl
  rw [j]
  have v := (l.transfer (ys:=ys) (u:=[1,2,4]) b (fun _ _ _ _ => rfl)).1
  simp only [rank,visible_eq l,visible_eq v,keeps,bit,List.tail_cons,r,true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [stable_iff,High,bit,List.tail_cons,s,r,d,ne_eq,n]
end R5ZStableY
