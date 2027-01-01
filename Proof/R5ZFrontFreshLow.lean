import R5ZFrontFreshRows

/-! 逆低遍。双裸处门闭，严格更小的列由父号与空槽决定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace R5ZFrontFresh
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5ZStableProtectBT (LowPre Flag Unwrap ReadLow match_slot)
open R5ZFrontBTWindow (height)
open R5ZRaisedBT (twice)
variable {A P R T U : Stack} {a b : Column} {z n : ℕ} {H K : Forest}

theorem low_empty (h : LowPre A Tree.empty.cols K.cols) : K = Tree.empty := by
  obtain ⟨B⟩ := K
  cases h;rfl

theorem low_compare (e : a.map Prod.fst = b.map Prod.fst)
    (slots : ∀ (i p : ℕ) (H K : Forest), a[i]? = some (p,H) → b[i]? = some (p,K) → LowPre A H.cols K.cols)
    (z n : ℕ) :
    let r := List.replicate n (z,(Tree.empty : Forest))
    (tokens a < tokens r → tokens b < tokens r) ∧ (a = r → b = r) := by
  dsimp only
  induction n generalizing a b with
  | zero =>
    refine ⟨fun h => (List.not_lt_nil _ h).elim,?_⟩
    rintro rfl;exact List.map_eq_nil_iff.mp e.symm
  | succ n ih =>
    rw [List.replicate_succ]
    cases a with
    | nil =>
      obtain rfl := List.map_eq_nil_iff.mp e.symm
      exact ⟨id,id⟩
    | cons v a =>
      obtain ⟨p,F⟩ := v
      obtain ⟨G,g⟩ := match_slot e (i:=0) (p:=p) (H:=F) rfl
      obtain ⟨B,rfl⟩ := List.head?_eq_some_iff.mp (show b.head? = some (p,G) by
        rw [List.head?_eq_getElem?];exact g)
      obtain ⟨lt,eq⟩ := ih (List.cons.inj e).2 (fun i => slots (i+1))
      have atHead := slots 0 p F G rfl rfl
      constructor
      · simp only [tokens_cons,List.cons_lt_cons_iff,Prod.Lex.lt_iff,ofLex_toLex,
          toLex_inj,Prod.mk.injEq]
        rintro (l|⟨⟨rfl,rfl⟩,v⟩)
        · exact .inl (.inl (l.resolve_right (fun k => k.2.not_ge (empty_le_D3 _))))
        exact .inr ⟨⟨rfl,low_empty atHead⟩,lt v⟩
      intro h
      obtain ⟨x,y⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj x
      rw [low_empty atHead,eq y]

theorem lead : forest (a::R) ≤ forest (b::T) ↔
    tokens a < tokens b ∨ a = b ∧ forest R ≤ forest T := by
  rw [← not_lt,board_lt,← not_lt,board_lt]
  change ¬tokens b :: board T < tokens a :: board R ↔ _
  rw [List.cons_lt_cons_iff,tokens_inj.eq_iff]
  rcases lt_trichotomy (tokens a) (tokens b) with k|k|k
  · simp [k,k.not_gt,(tokens_inj.ne_iff.mp k.ne).symm]
  · obtain rfl := tokens_inj k;simp
  simp [k,k.not_gt,(tokens_inj.ne_iff.mp k.ne).symm]

theorem low_bound (h : LowPre A R T) (u : forest R ≤ height z n) : forest T ≤ height z n := by
  induction h generalizing n with
  | nil => exact empty_le_D3 _
  | @cons A R T U b c action e slots _ _ ih =>
    cases n with
    | zero => exact (u.not_gt (by rfl)).elim
    | succ n =>
      rw [height,List.replicate_succ,lead] at u ⊢
      obtain ⟨lt,eq⟩ := low_compare e (fun i p H K => slots i p K H) z 2
      rcases u with l|⟨rfl,y⟩
      · exact .inl (lt l)
      have no : ¬ ∃ v, Flag A (twice z) v := by rintro ⟨_,_,k⟩;contradiction
      obtain rfl := (action.resolve_right (by rintro ⟨v,f,_⟩;exact no ⟨v,f⟩)).2
      exact .inr ⟨eq rfl,ih (n:=n) y⟩

theorem low_capped (h : LowPre A H.cols K.cols) (u : Capped z H) : Capped z K := by
  obtain ⟨n,g⟩ := u
  rw [← unpack H] at g
  exact ⟨n,by rw [← unpack K];exact low_bound h g⟩

theorem unwrap_table {v : Bool} (action : Unwrap z a v R T) (h : Table (z+1) R) : Table (z+1) T := by
  unfold Unwrap at action
  split at action
  · rename_i hit
    dsimp only at action
    split at action
    · rwa [action]
    obtain ⟨P,W,j,y,rfl⟩ := action
    obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp hit
    have tail := (table_cons.mp h).2
    have pre := tail.prefix (show top (z+1) R5ZStableProtectBT.one L <+: L from (read_high _ _ _ _).1)
    have pp := (table_shift (w:=z) (z:=z+1) (d:=1) (F:=forest P) (by omega)).mp (by rw [j];exact pre)
    refine table_split.mpr ⟨pp,?_⟩
    split at y
    · let V := top (z+1) R5ZStableProtectBT.one L
      change L = V ++ (shift (z+1) (V.length+1) W).cols at y
      rw [y] at tail
      have t := (table_append.mp tail).2
      rw [show z+1+1+V.length=z+1+(V.length+1) by omega] at t
      exact (table_shift le_rfl).mp t
    rw [y];exact h
  rwa [action.2]

theorem low_table (h : LowPre A R T) (v : Table A.length R) : Table A.length T := by
  induction h with
  | nil => exact .nil _
  | @cons A R T U b c action e slots _ _ ih =>
    obtain ⟨q,t⟩ := table_cons.mp v
    refine table_cons.mpr ⟨?_,?_⟩
    · intro p K m
      obtain ⟨i,k⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨H,g⟩ := match_slot e.symm k
      exact low_capped (slots i p K H g k) (q _ _ (List.mem_of_getElem? g))
    rw [List.length_append,List.length_singleton] at ih
    apply ih
    rcases action with ⟨_,rfl⟩|⟨_,_,a⟩
    · exact t
    exact unwrap_table a t

end R5ZFrontFresh
