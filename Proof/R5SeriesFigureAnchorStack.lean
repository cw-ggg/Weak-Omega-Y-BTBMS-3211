import R5SeriesFigureAnchorNew

/-! 固定同一上界，可作任意多次嵌套，每一层都带一个内部后继。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank lanes stems ports)
open BTBMS (Forest)
variable {K j r i n : ℕ} {p q s t : Data}

def stack (K j r : ℕ) (p : Data) : ℕ → Data := Nat.rec (motive:=fun _ => Data)
  (pack j r p (bump (unit K))) (fun _ q => pack j r p (bump q))

theorem build (a : Roof K j r p) (h : 0 < r) (d : Piece K true q) (l : q.2 < p.2) :
    let s := pack j r p (bump q)
    Added s ∧ Piece K false s ∧ s.2 < p.2 ∧ body s = bump q ∧
      width s = j + width q + 1 ∧ s.1.length = j + q.1.length + 1 := by
  have g := under_bump a h d.short.1 l
  have k := (Piece.succ d).short.1
  refine ⟨fresh a h d l,.port a h (.succ d) g,(occupy a h k g).2,
    (unpack a h k g).2.2.2.2.1,?_,?_⟩
  · rw [width_pack a,width_bump,Nat.add_assoc]
  rw [length_pack a h k g,bump,List.length_append,List.length_singleton,Nat.add_assoc]

theorem stack_pairs (a : Roof K j r p) (h : 0 < r) (n : ℕ) :
    let s := stack K j r p n
    Added s ∧ Piece K false s ∧ s.2 < p.2 ∧
      width s = (n+1)*(j+1)+1 ∧ s.1.length = width s+2 := by
  induction n with
  | zero =>
    obtain ⟨v,t,l,_,b,k⟩ := build a h .unit (a.lower h)
    have f : width (unit K) = 1 := by rw [Nest.Floor.wide];rfl
    rw [f] at b
    change _ = j + 3 + 1 at k
    change width (stack K j r p 0) = j+1+1 at b
    exact ⟨v,t,l,b.trans (by omega),k.trans (by rw [b])⟩
  | succ n ih =>
    obtain ⟨_,u,d,w,l⟩ := ih
    obtain ⟨v,t,f,_,b,k⟩ := build a h u.lift d
    change width (stack K j r p (n+1)) = j+width (stack K j r p n)+1 at b
    exact ⟨v,t,f,b.trans (by rw [Nat.succ_mul (n+1) (j+1),w];omega),k.trans (by rw [b,l];omega)⟩

theorem recover_stack (a : Roof K j r p) (h : 0 < r) (n : ℕ) :
    body (stack K j r p (n+1)) = bump (stack K j r p n) := by
  obtain ⟨_,v,l,_⟩ := stack_pairs a h n
  exact (build a h v.lift l).2.2.2.1

def specimen (K i m n : ℕ) : Data :=
  let p := Nest.Floor.many (Nest.basePoint K i) m
  stack K (3+i+m) (2+i) p n

theorem family (K i m n : ℕ) :
    Added (specimen K i m n) ∧ width (specimen K i m n) = (n+1)*(3+i+m+1)+1 := by
  obtain ⟨a,w⟩ := Nest.base_last K i
  have v : Roof K (3+i+m) (2+i) (Nest.Floor.many (Nest.basePoint K i) m) := by
    cases m with
    | zero =>
      rw [Nat.add_zero,Nest.Floor.many_zero,show 2+i=3+i-1 by omega]
      exact (old_roof a w.good.tier.1).1
    | succ m =>
      obtain ⟨b,_,e⟩ := All.many_last w.good a.len m
      exact ⟨(Nest.Floor.repeats w _).2,by omega,by omega,
        by rw [show 3+i+(m+1)=3+i+m+1 by omega,e,a.mark,show 3+i-1=2+i by omega]⟩
  obtain ⟨d,_,_,z,_⟩ := stack_pairs v (by omega) n
  exact ⟨d,z⟩

end R5Series.Figure.Gate
