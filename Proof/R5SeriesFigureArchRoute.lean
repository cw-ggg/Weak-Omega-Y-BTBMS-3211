import R5SeriesFigureArchSide

/-! 按需逐段读入。每个已接入的指标给出下一指标的上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
namespace Side
variable {α : Type} [DecidableEq α] {v : Side α} {f : α → Option Data} {y : α}

def Sound (v : Side α) (K : ℕ) (δ : Bool) (f : α → Option Data) :=
  ∀ {y p}, f y = some p → Shape K δ p ∧ v.key p = y

def finish (v : Side α) (δ : Bool) (f : α → Option Data) (y : α) (s : Data) : Option Data :=
  let u := row s (v.count (v.key s) y)
  if v.key u = y then some u else do
    let c ← f (v.back δ (v.key u) y)
    let t := project δ u c
    if c.2 < (four u).2 ∧ v.key t = y then some t else none

def path (v : Side α) (δ : Bool) (f : α → Option Data) (y : α) : ℕ → Data → Data → Option Data :=
  Nat.rec (motive:=fun _ => Data → Data → Option Data) (fun s _ => v.finish δ f y s)
    (fun _ rec s b =>
      if v.more (v.key (Wave.peak s)) y then do
        let q ← f (v.get (v.key s) y)
        if q.2 < b.2 then rec (roof s q) (bump q) else none
      else v.finish δ f y s)

def Route (K : ℕ) (δ : Bool) (s b t : Data) :=
  ∃ ls z n, Walk s b ls z ∧ (∀ q ∈ ls, Shape K true q) ∧
    (t = row z n ∨ ∃ c, Shape K true c ∧ c.2 < (four (row z n)).2 ∧ t = project δ (row z n) c)

theorem finish_sound (h : Sound v K true f) (b : Data) (e : v.finish δ f y s = some t) :
    Route K δ s b t ∧ v.key t = y := by
  simp only [finish,ite_eq_iff,bind,Option.bind_eq_some_iff,Option.some.injEq,reduceCtorEq,and_false,or_false] at e
  rcases e with ⟨m,rfl⟩|⟨_,_,c0,⟨l,m⟩,rfl⟩
  · exact ⟨⟨[],s,_,.stay _ _,by simp,.inl rfl⟩,m⟩
  exact ⟨⟨[],s,_,.stay _ _,by simp,.inr ⟨_,(h c0).1,l,rfl⟩⟩,m⟩

theorem path_sound (h : Sound v K true f) (e : v.path δ f y n s b = some t) :
    Route K δ s b t ∧ v.key t = y := by
  induction n generalizing s b with
  | zero => exact finish_sound h b e
  | succ n ih =>
    simp only [path,ite_eq_iff,bind,Option.bind_eq_some_iff,reduceCtorEq,and_false,or_false] at e
    rcases e with ⟨_,c,w,l,e⟩|⟨_,e⟩
    · obtain ⟨⟨ls,z,m,r,d0,u⟩,a⟩ := ih e
      refine ⟨⟨c::ls,z,m,.more l r,?_,u⟩,a⟩
      intro q g;rcases List.mem_cons.mp g with rfl|k
      · exact (h w).1
      exact d0 q k
    exact finish_sound h b e

theorem route_shape (u : Roof K j r p) (g : 0 < r) (d0 : Shape K true q) (l : q.2 < p.2)
    (e : Route K δ (pack j r p q) (boundAt j r p q) t) : Shape K δ t := by
  obtain ⟨ls,z,n,w,f0,h⟩ := e
  have v0 : Seat K j r p q ls z := ⟨u,g,d0.short,l,w,fun c h => (f0 c h).short⟩
  rcases h with rfl|⟨_,i0,h0,rfl⟩
  · exact .point v0 d0 f0 n
  exact .lower v0 d0 f0 i0 h0

end Side
end R5Series.Figure.Gate.Arch
