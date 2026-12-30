import R5SeriesFigureAnchorSpan

/-! 从任一侧读取双头上界与指标所在同侧的原始数据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank)
open Affine (num num_take)
open BTBMS (Forest)
variable {K j r i n h : ℕ} {p q s t : Data}

def headY (s : List ℕ) : Data := viewY.build (s.take (indexY s+1+2)) (indexY s)

def headB (x : Forest) : Data := viewB.build (Project.cutB x (indexB x+1)) (indexB x)

def bodyY (s : List ℕ) := pullY (indexY s) (s.take (spanY s)) (headY s).1

def bodyB (x : Forest) := pullB (indexB x) (Digit.parent x (indexB x)) (Project.cutB x (spanB x))

def body (p : Data) : Data := (bodyY p.1,bodyB p.2)

theorem Window.head (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r) :
    headY p.1 = q ∧ headB p.2 = q := by
  obtain ⟨v,w⟩ := a.indices e
  rw [headY,headB,v,w]
  change viewY.build (cut p (j+1)).1 j = _ ∧ viewB.build (cut p (j+1)).2 j = _
  rw [a.floor_eq e g];exact ⟨(viewY.eq a.roof g).2,(viewB.eq a.roof g).2⟩

theorem Window.index (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r) :
    Index K (body p) ∧ (body p).2 < q.2 ∧ slice p = pack j r q (body p) := by
  obtain ⟨v,w⟩ := a.indices e
  obtain ⟨s,d,l,z⟩ := (a.dissect e g).1
  have t : body p = s := by
    rw [body,bodyY,bodyB,v,w,(a.threshold e g).2,(a.head e g).1]
    change (pullY j (slice p).1 q.1,pullB j r (slice p).2) = s
    rw [z,pull_Y a.roof g d l,pull_B a.roof]
  rw [t];exact ⟨d,l,z⟩

theorem Window.shrink (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r) :
    spanY p.1 = j + (bodyY p.1).length ∧ spanB p.2 = j + (bodyB p.2).cols.length ∧
    (bodyY p.1).length < p.1.length ∧ (bodyB p.2).cols.length < p.2.cols.length := by
  obtain ⟨_,l,w,_⟩ := a.dissect e g
  obtain ⟨d,c,z⟩ := a.index e g
  rw [z,length_pack a.roof g d c] at l
  rw [z,width_pack a.roof,Nest.Floor.wide] at w
  have b : spanY p.1 ≤ p.1.length := by
    have u := (a.dissect e g).2.1
    rw [slice,List.length_take] at u;omega
  have f : spanB p.2 ≤ width p := by
    have u := (a.dissect e g).2.2.1
    change spanB p.2 = width (cut p (spanB p.2)) at u;rw [width_cut] at u;omega
  rw [Nest.Floor.wide] at f
  have t := a.roof.wide
  change _ = j+(bodyY p.1).length at l
  change _ = j+(bodyB p.2).cols.length at w
  exact ⟨l,w,by omega,by omega⟩

theorem unpack (f : Roof K j r p) (g : 0 < r) (d : Index K q) (l : q.2 < p.2) :
    let s := pack j r p q
    indexY s.1 = j ∧ indexB s.2 = j ∧ headY s.1 = p ∧ headB s.2 = p ∧ body s = q ∧
      EqualRank s.1 s.2 := by
  let s := pack j r p q
  have o : Occupied K j r p s := ⟨_,d,l,rfl⟩
  have a := o.window f g
  have e := (o.matched f g).rank
  obtain ⟨v,w⟩ := a.indices e
  obtain ⟨x,y⟩ := a.head e g
  obtain ⟨i,k⟩ := o.whole f g
  refine ⟨v,w,x,y,?_,e⟩
  change body s = _
  rw [body,bodyY,bodyB,v,w,i,k,x,(a.threshold e g).2,List.take_length]
  have he : Project.cutB s.2 (width s) = s.2 := All.full s le_rfl
  rw [he,pull_Y f g d l,pull_B f]

theorem Window.complete (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r) :
    (spanY p.1 = p.1.length ↔ spanB p.2 = width p) ∧
    (spanY p.1 = p.1.length ↔ Occupied K j r q p) := by
  obtain ⟨t,l,w,v⟩ := a.dissect e g
  rcases v with k|b
  · rw [k] at t l w
    exact ⟨iff_of_true l w,iff_of_true l t⟩
  have k := l.trans_lt b.word
  have n := w.trans_lt b.width
  exact ⟨iff_of_false k.ne n.ne,iff_of_false k.ne (fun d => k.ne (d.whole a.roof g).1)⟩

end R5Series.Figure.Gate
