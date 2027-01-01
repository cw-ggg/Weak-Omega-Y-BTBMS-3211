import R5ZPasteRepeat

/-! 在每个实际接入位置重复任意双裸块，包括非帽。 -/
set_option maxHeartbeats 1600000
namespace R5ZPaste
open R5PointAnchor (code duo)
open R5WReselectReview (Cut)
open BTBMS BTBMS.Scan BTBMS.Closure R5ZFan R5ZSupportBT
open R4Validity (enc col)
open TBMSY.BTBMS.NER.Raw.Scope (headP)
open TBMSY.BTBMS.NER.Raw (raised_columns)
variable {x y a b : Cut} {d t : Forest} {ws : List Forest} {i : ℕ}

theorem last_block (p : DoubleBlock d) (h : Admission x y d) :
    Period.Last (code y).columns x.val.val.cols.length := by
  obtain ⟨cs,e⟩ := (p.shifted (x.val.val.cols.length-1)).start
  have k := (p.shifted (x.val.val.cols.length-1)).2
  rw [e,List.tail_cons] at k
  rw [Period.Last,code,R4Validity.columns,h.2.2,adjoin,Tree.cols,List.map_append,e,List.map_cons,col_double]
  constructor
  · simp
  rw [← List.drop_drop,show x.val.val.cols.length = (x.val.val.cols.map col).length by simp,List.drop_left]
  intro c m
  obtain ⟨v,t,rfl⟩ := List.mem_map.mp m
  have f := k v t
  cases v with
  | nil => contradiction
  | cons a v =>
    change 1 < headP (col (a::v))
    rw [headP,R4Validity.entries]
    exact Nat.succ_lt_succ (show 0 < a.1 from of_decide_eq_true f)

theorem next_eq (p : DoubleBlock d) (h : Admission x y d) :
    Period.next (code y).columns x.val.val.cols.length =
    (enc (shift 1 (y.val.val.cols.length-1) d)).columns := by
  let i := x.val.val.cols.length
  have k := double_at (admitted_front p h).1
  have l : i < y.val.val.cols.length := (List.getElem?_eq_some_iff.mp (admitted_front p h).1).1
  have a : tailAt y.val.val i = shift 1 (i-1) d := by
    rw [tailAt,h.2.2,adjoin,Tree.cols,List.drop_left]
    cases shift 1 (i-1) d;rfl
  have b : normalTail y.val.val i = d := by
    have inj : Function.Injective (shift 1 (i-1)) := StrictMono.injective (fun _ _ t => (shift_lt_shift _ _).mpr t)
    exact inj (k.restore.trans a)
  have u := k.shifted k.pos l.le
  rw [b] at u
  rw [← u,← R4Validity.raise_enc,raised_columns,tailAt,R4Validity.columns,Tree.cols,List.map_drop,
    Period.next,code,R4Validity.columns,List.length_map]
  have m := (last_block p h).1
  have w := (List.getElem?_eq_some_iff.mp m).1
  rw [code,R4Validity.columns] at w m
  rw [List.drop_eq_getElem_cons w,(List.getElem?_eq_some_iff.mp m).2,List.map_cons]
  have e : TBMSY.BTBMS.NER.Raw.raiseColumn (i+1) (y.val.val.cols.length-i) duo = duo := by
    have z : 0 < i := k.pos
    simp [duo,R5PointAnchor.bare,TBMSY.BTBMS.NER.Raw.raiseColumn,TBMSY.BTBMS.NER.bump,
      TBMSY.BTBMS.NER.Raw.raise,show 1 < i+1 by omega]
  rw [e]

theorem install (s : Strong x.val.val) (p : DoubleBlock d) (e : adjoin x.val.val d = y.val.val) :
    Admission x y d ∧ doubles y.val.val = doubles x.val.val ++ [d] := by
  obtain ⟨u,r,g,_,n⟩ := high_spec s
  have w := rebuild s
  rw [r] at w
  have len := congrArg (fun z : Forest => z.cols.length) w
  rw [Tree.cols,List.length_append] at len
  have z : Word (doubles x.val.val ++ [d]) := by
    intro b m
    rcases List.mem_append.mp m with t|t
    · exact doubles_block ((strong_raw _).mp s).1 t
    obtain rfl := List.mem_singleton.mp t;exact p
  have q := encode_append (x:=y) g n z (by
    rw [← e,adjoin,Tree.cols,emit_snoc,len,← List.append_assoc]
    exact congrArg (· ++ _) (congrArg Tree.cols w).symm)
  refine ⟨⟨s,⟨q.1,?_⟩,e.symm⟩,q.2.2⟩
  intro t;have v := q.2.2;rw [t] at v
  change [] = _ at v;simp at v

theorem repeat_block (p : DoubleBlock d) (h : Admission x y d) : ∃ z, Admission y z d := by
  obtain ⟨z,t⟩ := Period.repeat_cols (last_block p h)
  rw [next_eq p h] at t
  refine ⟨z,(install h.2.1.1 p ?_).1⟩
  apply R4Validity.enc_injective
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [adjoin,R4Validity.columns,Tree.cols,List.map_append]
  simp only [code,R4Validity.columns] at t ⊢
  exact t.symm

theorem supplied_iff : Supplied d ↔ DoubleBlock d ∧ ∃ x y, Admission x y d := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,.inl h.2⟩⟩
  rcases h.2 with v|⟨a,s,q,rfl⟩
  · exact v
  exact ⟨_,cap_admission s q⟩

theorem actual_iff : Supplied d ↔ ∃ x : Cut, Strong x.val.val ∧ d ∈ doubles x.val.val := by
  constructor
  · intro h;obtain ⟨p,a,b,t⟩ := supplied_iff.mp h
    exact ⟨b,t.2.1.1,by rw [(install t.1 p t.2.2.symm).2];simp⟩
  rintro ⟨x,s,m⟩;exact supplied s (doubles_sub (x:=x) m)

theorem first_least (s : Strong x.val.val) (e : letters x.val.val = d :: ws) :
    ∃! a : Cut, support d = a.val.val ∧ Least d a := by
  have t : ∃ a : Cut, support d = a.val.val ∧ Least d a := by
    by_cases k : lift (high x.val.val) = d
    · obtain ⟨u,j,g,_,n⟩ := high_spec s
      rw [j] at k;rw [← k]
      exact ⟨u,cap_support g n,cap_reinsert g n⟩
    exact R5ZSupportBT.first_least s e k
  obtain ⟨a,b⟩ := t
  exact ⟨_,b,fun _ k => raw_injective (k.1.symm.trans b.1)⟩
end R5ZPaste
