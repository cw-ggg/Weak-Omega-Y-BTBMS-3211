import R5ZRaiseImageBTPieces
set_option maxHeartbeats 2200000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial (paintAll moved movedCol value_eq)
open R5ZRaisedBT hiding outer
open R5ZTreeBT (packet)
variable {s t : Forward} {f : ℕ → ℕ} {p n r i : ℕ}
  {c : Column} {cs ds bs : List Column} {v d : Forest} {l : Layer} {b : Book} {w : List Forest}

open R5ZRenameBT (Bounded)
open R5ZBTMaterial (on_zone)
variable {stk : Stack} {m : Mark}

-- 单裸定位据 ../rename-bt/R5ZRenameBTWeak.lean，原生性由整片给出。
theorem gap_bound (l : p < stk.length+1) (u : Native v) (ex : Exit p ds)
    (g : m ∈ visits n (.node (paintAll (stk.length+1) p v.cols ++ ds)))
    (w : (m.extend stk).pays = true) (b : best d = (m.extend stk).value) :
    Bounded d ∨ ∃ a ∈ visits n (.node ds),
      m = a.extend ((paintAll (stk.length+1) p v.cols).map R5ZSupportBT.whole) := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨x,rfl⟩ := u
    obtain ⟨bs,c,t,q,k⟩ := visit_iff.mp g
    have eq : paintAll (stk.length+1) p x.val.val.cols ++ ds = bs ++ c::t := q
    rcases List.append_eq_append_iff.mp eq with ⟨es,e,z⟩|⟨es,e,z⟩
    · right;subst bs
      rcases k with ⟨a,i,G,ts,j,v,y,rfl⟩|⟨ne',rfl⟩
      · exact ⟨j.extend (es.map R5ZSupportBT.whole ++ [active a i]),visit_iff.mpr
          ⟨es,_,_,z,.inl ⟨_,_,_,_,_,v,y,rfl⟩⟩,by simp [Mark.extend,List.append_assoc]⟩
      exact ⟨⟨es.map R5ZSupportBT.whole,c,.node t⟩,visit_iff.mpr ⟨es,_,_,z,.inr ⟨ne',rfl⟩⟩,
        by simp [Mark.extend]⟩
    cases es with
    | nil =>
      rw [List.append_nil] at e;rw [e]
      right
      rcases k with ⟨a,i,G,ts,j,v,y,rfl⟩|⟨ne',rfl⟩
      · exact ⟨j.extend [active a i],visit_iff.mpr ⟨[],_,_,z.symm,.inl ⟨_,_,_,_,_,v,y,rfl⟩⟩,by simp [Mark.extend,List.append_assoc]⟩
      exact ⟨⟨[],c,.node t⟩,visit_iff.mpr ⟨[],_,_,z.symm,.inr ⟨ne',rfl⟩⟩,by simp [Mark.extend]⟩
    | cons a es =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj z
      have f := e
      obtain ⟨rfl,rfl⟩ := on_zone f k w
      rw [Mark.value,Mark.extend,List.length_append,List.length_map,show stk.length+bs.length+1 =
        stk.length+1+bs.length by omega] at b
      left;apply R5ZRenameBT.piece_upper f l b
      cases ds with
      | nil => exact .inl rfl
      | cons a es =>
        right;refine ⟨a,es,rfl,?_⟩
        cases a with
        | nil => rfl
        | cons x => exact decide_eq_false (ex x.1 rfl).not_ge

theorem ordinary_bound (u : Ordinary r cs) (size : r = stk.length+1)
    (g : m ∈ visits n (.node cs)) (w : (m.extend stk).pays = true)
    (b : best d = (m.extend stk).value) (a : m.current = bare p) : Bounded d := by
  induction u generalizing n m stk with
  | nil => exact (visit_nonempty g rfl).elim
  | @gap r q v cs l h _ ex _ it =>
    subst r
    rcases gap_bound l h ex g w b with t|⟨j,k,rfl⟩
    · exact t
    refine it (stk:=stk ++ (paintAll (stk.length+1) q v.cols).map R5ZSupportBT.whole) ?_ k ?_ ?_ a
    · simp [paintAll];omega
    · simpa only [Mark.extend,List.append_assoc] using w
    simpa only [Mark.extend,List.append_assoc] using b
  | @keep r c cs e _ _ ir it =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨bs,d',t,k,y⟩ := visit_iff.mp g
      rw [Tree.cols] at k
      cases bs with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj k
        rcases y with ⟨es,q,G,ts,j,f,z,rfl⟩|⟨_,rfl⟩
        · have mm : (q,G) ∈ c := by rw [f];simp
          refine ir _ mm (stk:=stk ++ [active es q]) (n:=n) (m:=j) (by simp [size]) ?_ ?_ ?_ a
          · cases G;exact z
          · simpa only [Mark.extend,List.append_assoc,List.map_nil,List.nil_append] using w
          simpa only [Mark.extend,List.append_assoc,List.map_nil,List.nil_append] using b
        have t := e.symm.trans (port_iff.mpr a);contradiction
      | cons x bs =>
        obtain ⟨rfl,k'⟩ := List.cons.inj k
        have t' : ∃ t ∈ visits (n+1) (.node cs), m = t.extend [whole c] := by
          rcases y with ⟨es,q,G,ts,j,f,z,rfl⟩|⟨ne,rfl⟩
          · exact ⟨j.extend (bs.map R5ZSupportBT.whole ++ [active es q]),visit_iff.mpr
              ⟨_,_,_,k',.inl ⟨_,_,_,_,_,f,z,rfl⟩⟩,rfl⟩
          exact ⟨⟨bs.map R5ZSupportBT.whole,d',.node t⟩,visit_iff.mpr ⟨_,_,_,k',.inr ⟨ne,rfl⟩⟩,rfl⟩
        obtain ⟨t',l,rfl⟩ := t'
        refine it (stk:=stk ++ [whole c]) (by simp [size]) l ?_ ?_ a
        · simpa only [Mark.extend,List.append_assoc,List.map_singleton] using w
        simpa only [Mark.extend,List.append_assoc,List.map_singleton] using b
end R5ZRaiseImageBT
