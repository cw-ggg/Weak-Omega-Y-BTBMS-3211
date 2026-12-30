import R5SeriesFigureFallSpan

/-! 以两侧各自的最长截点逆向分离新幂式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Gate.Fall
open R5Translator (EqualRank)
open Affine (num)
open BTBMS (Forest)
variable {K j r a m n : ℕ} {p q s t : Data}

def unY (i : ℕ) (y : List ℕ) := if y < y.take i ++ [3] then y.take 2 ++ y.drop i else y

def undoY (i : ℕ) (y : List ℕ) := y.take 2 ++ (y.drop i).map Nat.pred

def un (t : Data) := (unY (spanY t.1) t.1,pullB (spanB t.2) 0 t.2)

def undo (t : Data) := (undoY (spanY t.1) t.1,pullB (spanB t.2) 0 t.2)

def project (δ : Bool) (s q : Data) := if δ then raise s q else whole s q

def restore (δ : Bool) (t : Data) := if δ then undo t else un t

theorem basic (b : Mark K j r p s) (d : Index K q) (l : q.2 < (four s).2) :
    2 < s.1.length ∧ 0 < s.2.cols.length ∧ 2 < q.1.length ∧
      s.1.take 2 = q.1.take 2 ∧ Short K q := by
  have w : Short K q := ⟨d,l.trans b.short.2.2⟩
  have z := b.short.1.1.positive
  rw [Nest.Floor.wide] at z
  exact ⟨(Zero.lower b.short.1).1,z,(Zero.lower w).1,
    (Zero.lower b.short.1).2.2.1.trans (Zero.lower w).2.2.1.symm,w⟩

theorem un_whole (b : Mark K j r p s) (d : Index K q) (l : q.2 < (four s).2) :
    un (whole s q) = q := by
  obtain ⟨w,z,_,e,a⟩ := basic b d l
  obtain ⟨m,_,u,v⟩ := point b.limit b.short.2.2 d l
  obtain ⟨_,f,g,h,_⟩ := b.sync m u v.le
  rw [un,g,h,Nest.Floor.wide,unY,f.left,whole,enter,unpower _ _ z]
  split
  · rw [if_pos (Zero.under a _),List.take_append_of_le_length w.le,e,List.drop_left,List.take_append_drop]
  · rfl

theorem undo_raise (b : Mark K j r p s) (d : Index K q) (l : q.2 < (four s).2) :
    undo (raise s q) = q := by
  obtain ⟨w,z,_,e,_⟩ := basic b d l
  obtain ⟨m,u,v⟩ := raised b.limit d l
  obtain ⟨_,_,g,h,_⟩ := b.local_sync m u v.le
  rw [undo,g,h,Nest.Floor.wide,undoY,raise,unpower _ _ z,List.take_append_of_le_length w.le,
    e,List.drop_left,List.map_map,show Nat.pred ∘ Nat.succ = id from rfl,List.map_id,List.take_append_drop]

theorem restore_project (δ : Bool) (b : Mark K j r p s) (d : Index K q) (l : q.2 < (four s).2) :
    restore δ (project δ s q) = q := by
  cases δ
  · exact un_whole b d l
  exact undo_raise b d l

theorem project_sizes (δ : Bool) (b : Mark K j r p s) (d : Index K q) (l : q.2 < (four s).2) :
    let t := project δ s q
    s.1.length < t.1.length ∧ width t = width s + width q ∧
      (δ = true → q.1.length < t.1.length) ∧ width q < width t := by
  obtain ⟨w,z,_,_,_⟩ := basic b d l
  have u : width (project δ s q) = width s + width q := by
    rw [Nest.Floor.wide,Nest.Floor.wide,Nest.Floor.wide]
    cases δ <;> exact power_cols s q
  have r := b.short.1.1.positive
  refine ⟨?_,u,?_,by omega⟩
  · cases δ with
    | false =>
      obtain ⟨m,_,e,f⟩ := point b.limit b.short.2.2 d l
      exact (b.window m e f.le).2.word
    | true =>
      obtain ⟨m,e,f⟩ := raised b.limit d l
      exact (b.local_sync m e f.le).2.1.word
  intro e;subst δ;rw [project,if_pos rfl,raise,List.length_append,List.length_map,List.length_drop];omega

structure Read (j : ℕ) (p s t : Data) : Prop where
  left : indexY t.1 = j
  right : indexB t.2 = j
  first : headY t.1 = p
  second : headB t.2 = p
  pre : slice t = s
  body_eq : body t = body s
  tier : tierY t.1 = tierY p.1 ∧ tierB t.2 = tierY p.1

theorem read (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : s.2 < t.2) (u : t.2 ≤ (four s).2) :
    Read j p s t := by
  obtain ⟨w,_,_,_,v⟩ := b.sync e l u
  obtain ⟨i,k⟩ := w.indices e
  obtain ⟨x,y⟩ := w.head e b.pos
  refine ⟨i,k,x,y,v,?_,by rw [w.tier,Zero.Window_tier w e,b.roof.good.tier.1];exact ⟨rfl,rfl⟩⟩
  obtain ⟨q,d,h,rfl⟩ := b.occ
  rw [(unpack b.roof b.pos d h).2.2.2.2.1,body,bodyY,bodyB,i,k,x,(w.threshold e b.pos).2]
  change (pullY j (slice t).1 p.1,pullB j r (slice t).2) = q
  rw [v,pull_Y b.roof b.pos d h,pull_B b.roof]

theorem read_local (b : Mark K j r p s) (e : Index K t) (l : s.2 < t.2) (u : t.2 ≤ (four s).2) :
    Read j p s t := by
  obtain ⟨v,z,rfl,d⟩ := e
  have e : Index K (raw v z) := ⟨_,_,rfl,d⟩
  obtain ⟨y,a⟩ := R5WEquality.iso.surjective z
  have m : EqualRank y.val.val z.val.val := ⟨_,_,rfl,rfl,by rw [← a,R5HighIntegrate.rank]⟩
  have r0 := read (t:=raw y z) b m l u
  have n : EqualRank v.val.val (R5WEquality.iso v).val.val :=
    ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso v).symm⟩
  have v0 := b.limit.matched
  have l' := (lt v0.1.rank n).mp ((b.short.1.1.lt e).mpr l)
  have u' := le_of_not_gt fun d => u.not_gt ((b.short.2.1.lt e).mp ((lt v0.2.rank n).mpr d))
  have l0 := read (t:=raw v (R5WEquality.iso v)) b n l' u'
  exact ⟨l0.left,r0.right,l0.first,r0.second,(b.local_sync e l u).2.2.2.2,
    Prod.ext (by have c := congrArg Prod.fst l0.body_eq;exact c)
      (by have c := congrArg Prod.snd r0.body_eq;exact c),l0.tier.1,r0.tier.2⟩

theorem read_project (δ : Bool) (b : Mark K j r p s) (d : Index K q) (l : q.2 < (four s).2) :
    Read j p s (project δ s q) := by
  cases δ
  · obtain ⟨m,_,e,f⟩ := point b.limit b.short.2.2 d l
    exact read b m e f.le
  obtain ⟨m,e,f⟩ := raised b.limit d l
  exact read_local b m e f.le

theorem read_four (b : Mark K j r p s) : Read j p s (four s) := by
  obtain ⟨m,n⟩ := b.limit.matched
  have l : s.1 < (four s).1 := List.lt_iff_lex_lt _ _ |>.mpr (by
    simpa only [List.append_nil,four] using
      (List.Lex.append_left (fun a b : ℕ => a < b) (t₁:=[]) (t₂:=[4]) .nil s.1))
  exact read b n.rank ((lt m.rank n.rank).mp l) le_rfl

end R5Series.Figure.Gate.Fall
