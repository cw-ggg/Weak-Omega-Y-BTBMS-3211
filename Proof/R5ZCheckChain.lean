import R5GlobalAtom

/-! 非零纯终项的链。先证明普通侧的无限族取支路径，
再在原始零基森林上识别 `chain.cpp` 的档次与父号。
-/
set_option maxHeartbeats 1800000
namespace R5ZCheck.Chain
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open KCheck.UnderK.Second LetterHeight

/-- `ds` 的表项是该层双宿主数，即程序记录的组次数减一。-/
def height (v : ℕ) (ds : List ℕ) (e : ℕ) : Expr :=
  ds.foldr (fun d tail u => (pile u d).snoc ((bare (u+1)).snoc 1 (tail (u+d+1))))
    (fun u => pile u e) v

theorem height_cons (v d : ℕ) (ds : List ℕ) (e : ℕ) :
    height v (d :: ds) e =
      (pile v d).snoc ((bare (v+1)).snoc 1 (height (v+d+1) ds e)) := rfl

theorem height_nil (v e : ℕ) : height v [] e = pile v e := rfl

def born (v n e : ℕ) : List Column :=
  match n with
  | 0 => []
  | m+1 => [(bare (v+1)).snoc 1 (height (v+e+1) (List.replicate m e) e)]

theorem assemble (v n e : ℕ) :
    Expr.ofColumns ((pile v e).columns ++ born v n e) = height v (List.replicate n e) e := by
  cases n with
  | zero => rw [born,List.append_nil,Trim.recover];rfl
  | succ m =>
    rw [born,List.replicate_succ,height_cons,Expr.ofColumns,List.foldl_append,
      show (pile v e).columns.foldl Expr.snoc .nil = pile v e from Trim.recover _];rfl

def focus (v e : ℕ) : Focus := ⟨v+1,v+1+e+1,bare (v+1),1,false⟩

theorem copies (v e j n : ℕ) :
    loop (focus v e) .nil [(1,pile v (e+1))] j n = born (v+j*(e+1)) n e := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop,ih,prepend]
    have gap : v+1+e+1-(v+1) = e+1 := by omega
    simp only [focus,gap,if_true]
    let k := (j+1)*(e+1)
    have high : insertHigh (v+1) k 1 (born (v+k) n e) [(1,pile v (e+1))] =
        [(1,height (v+k) (List.replicate n e) e)] := by
      change [(1,replace (v+1) k (born (v+k) n e) 0 (pile v (e+1)))] = _
      rw [pile_succ,replace,pile_raise _ _ _ _ le_rfl,assemble]
    have low : (bare (v+1)).entries.map (raised (v+1) (j*(e+1))) =
        [(v+j*(e+1)+1,.nil)] := by
      simp [bare,Column.entries,raised,bump,raise,Nat.add_right_comm]
    rw [high,low,born, show v+k = v+j*(e+1)+e+1 by dsimp [k];rw [Nat.succ_mul];omega]
    rfl

def Owner (c : Column) := c = .nil ∨ ∃ t, c = bare t

theorem keep (v e : ℕ) (c : Column) (h : Owner c) :
    retain (v+1) (e+1) (c.snoc 1 (pile v (e+1))).entries (bare (v+1)).entries =
      [(1,pile v (e+1))] := by
  rcases h with rfl|⟨t,rfl⟩
  · change retain _ _ [(1,pile v (e+1))] [(v+1,.nil)] = _
    have a : TBMS.Native.cmp (raise (v+1) (e+1) (pile v (e+1))) .nil = .gt := by
      rw [pile_raise _ _ _ _ le_rfl,TBMS.Native.cmp,expr_comparators,pile,
        TBMSY.Band.list_columns,stack,List.replicate_succ];rfl
    rw [retain];simp only [a,retain]
  change retain _ _ [(t,.nil),(1,pile v (e+1))] [(v+1,.nil)] = _
  rw [retain]
  change retain _ _ [(1,pile v (e+1))] [] = _
  rw [retain]

theorem end_step (k : ℕ) (b : Expr) (c : Column) (h : Owner c) (v : ℕ)
    (eq : k + b.columns.length = v) (e n : ℕ) :
    run k (b.snoc (c.snoc 1 (pile v (e+1)))) n =
      some (b.snoc (c.snoc 1 (height v (List.replicate n e) e))) := by
  have a : locate (v+1) (pile v (e+1)) = some ⟨v+1,v+1+e+1,bare (v+1),0,false⟩ := by
    rw [pile_succ,two,locate,pile_length,locate]; simp [bare]
  rw [run,eq,a]
  simp only [Bool.false_eq_true,false_and,false_or,lt_self_iff_false,↓reduceIte]
  change splice k (b.snoc (c.snoc 1 (pile v (e+1)))) (focus v e) n = _
  let w := c.snoc 1 (pile v (e+1))
  have size : (b.snoc w).columns.length = b.columns.length+1 := by simp [Expr.columns]
  have atEnd : (b.snoc w).columns[v+1-k-1]?.getD .nil = w := by
    rw [show v+1-k-1 = b.columns.length by omega,Expr.columns,List.getElem?_append_right le_rfl,
      Nat.sub_self];rfl
  have suffix : (b.snoc w).columns.drop (v+1-k) = [] :=
    List.drop_eq_nil_of_le (by omega)
  have gap : v+1+e+1-(v+1) = e+1 := by omega
  change splice k (b.snoc w) (focus v e) n = _
  rw [splice]
  simp only [focus,size,atEnd,suffix,gap]
  rw [if_neg (by omega)]
  have ku : retain (v+1) (e+1) w.entries (bare (v+1)).entries = [(1,pile v (e+1))] := keep v e c h
  rw [ku,if_neg (by simp)]
  change some (replace 0 0 (loop (focus v e) .nil [(1,pile v (e+1))] 0 n) 1 (b.snoc w)) = _
  rw [copies,Nat.zero_mul,Nat.add_zero]
  unfold w
  rw [replace,fixed0,fixedCol,pile_succ,replace,fixed0,assemble]
  simp [bump]

theorem located (v : ℕ) (ds : List ℕ) (e : ℕ) :
    ∃ f, locate (v+1) (height v ds (e+1)) = some f ∧ v+1 ≤ f.root ∧ f.special = false := by
  induction ds generalizing v with
  | nil =>
    refine ⟨⟨v+1,v+1+e+1,bare (v+1),0,false⟩,?_,le_rfl,rfl⟩
    rw [height_nil,pile_succ,two,locate,pile_length,locate];simp [bare]
  | cons d ds ih =>
    obtain ⟨f,h,r,s⟩ := ih (v+d+1)
    refine ⟨above f,?_,show v+1 ≤ f.root by omega,s⟩
    rw [height_cons,locate,pile_length,show v+1+d = v+d+1 by omega,h]

theorem deep_step (k : ℕ) (b : Expr) (c : Column) (h : Owner c) (v : ℕ)
    (eq : k + b.columns.length = v) (e n : ℕ) (ds : List ℕ) :
    run k (b.snoc (c.snoc 1 (height v ds (e+1)))) n =
      some (b.snoc (c.snoc 1 (height v (ds ++ List.replicate n e) e))) := by
  induction ds generalizing k b c v with
  | nil => exact end_step k b c h v eq e n
  | cons d ds ih =>
    have a : v+1+(pile v d).columns.length = v+d+1 := by rw [pile_length];omega
    obtain ⟨f,t,u,w⟩ := located (v+d+1) ds e
    rw [height_cons,List.cons_append,height_cons,run,eq,locate,a,t]
    have r : v+1 < f.root := by omega
    simp only [above, w, Bool.false_eq_true,false_and,false_or,r,↓reduceIte]
    rw [ih _ _ _ (.inr ⟨_,rfl⟩) _ a]; rfl

theorem raw_step (ds : List ℕ) (e n : ℕ) :
    Raw.fs (wrap (height 1 ds (e+1))) n =
      some (wrap (height 1 (ds ++ List.replicate n e) e)) :=
  deep_step 0 one .nil (.inl rfl) 1 rfl e n ds

/-- 在去掉折叠的占位以后，右侧宿主的实际零基号是 `v+d+1`。 -/
def inner (v : ℕ) (ds : List ℕ) (e : ℕ) : BTBMS.Forest :=
  ds.foldr (fun d tail u => BTBMS.Tree.node
    (List.replicate d [(u,.empty),(u,.empty)] ++ [[(u,.empty),(0,tail (u+d+1))]]))
    (fun u => .node (List.replicate e [(u,.empty),(u,.empty)])) v

def ordinary (ds : List ℕ) (e : ℕ) : BTBMS.Forest := .node [[],[(0,inner 1 ds e)]]

open R4Validity (enc col cell enc_node enc_snoc enc_empty enc_injective)
open R5WReselectReview (Cut point)
open R5PointAnchor (code child)

theorem inner_code (v : ℕ) (ds : List ℕ) (e : ℕ) : enc (inner v ds e) = height v ds e := by
  induction ds generalizing v with
  | nil =>
    change enc (.node (List.replicate e [(v,.empty),(v,.empty)])) = pile v e
    simp only [enc_node,List.map_replicate,col,List.map_cons,List.map_nil,cell,enc_empty]; rfl
  | cons d ds ih =>
    change enc (.node (List.replicate d [(v,.empty),(v,.empty)] ++
      [[(v,.empty),(0,inner (v+d+1) ds e)]])) = _
    rw [enc_snoc,height_cons]
    simp only [enc_node,List.map_replicate,col,List.map_cons,List.map_nil,cell,enc_empty,ih];rfl

theorem encoded (ds : List ℕ) (e : ℕ) : enc (ordinary ds e) = wrap (height 1 ds e) := by
  simp only [ordinary,enc_node,col,List.map_cons,List.map_nil,cell,inner_code];rfl

theorem actual (b : Cut) (ds : List ℕ) (e n : ℕ) (h : b.val.val = ordinary ds (e+1)) :
    (child b n).val.val = ordinary (ds ++ List.replicate n e) e := by
  apply enc_injective
  change code (child b n) = _
  apply R5PointAnchor.next_code
  rw [code,h,encoded,encoded,raw_step]

theorem native_step (b : Cut) (ds : List ℕ) (e n : ℕ) (h : b.val.val = ordinary ds (e+1)) :
    BTBMS.expand b.val.val n = some (ordinary (ds ++ List.replicate n e) e) := by
  rw [R5PointAnchor.expand,actual b ds e n h]

open R5TriProbe (follow follow_cons)

theorem zeros (ds : List ℕ) (e k : ℕ) (b : Cut) (h : b.val.val = ordinary ds (e+k)) :
    ∃ c : Cut, follow b.val.val (List.replicate k 0) = some c.val.val ∧ c.val.val = ordinary ds e := by
  induction k generalizing b with
  | zero => exact ⟨b,rfl,h⟩
  | succ k ih =>
    have a := actual b ds (e+k) 0 h
    rw [List.replicate_zero,List.append_nil] at a
    rw [List.replicate_succ,follow_cons,R5PointAnchor.expand,Option.bind_some]
    exact ih (child b 0) a

abbrev Group := ℕ × ℕ

/-- `levels` 除末项外与 `counts` 对齐。相邻组的等级严格下降。 -/
def Legal (gs : List Group) (e : ℕ) : Prop :=
  0 < e ∧ gs.Pairwise (fun a b => b.1 < a.1) ∧ ∀ g ∈ gs, e < g.1 ∧ 0 < g.2

instance (gs : List Group) (e : ℕ) : Decidable (Legal gs e) := by unfold Legal; infer_instance

def digits (gs : List Group) : List ℕ := gs.flatMap fun a => List.replicate a.2 (a.1-1)

def encode (gs : List Group) (e : ℕ) := ordinary (digits gs) e

/-- 第一支为最高级减一，随后各级的组数为支号，被略去的级补 0。 -/
def path (gs : List Group) (e : ℕ) : List ℕ :=
  gs.foldl (fun beginAt a z => beginAt a.1 ++ a.2 :: List.replicate (a.1-1-z) 0)
    (fun z => [z-1]) e

theorem follow_append (x : BTBMS.Forest) (a b : List ℕ) :
    follow x (a ++ b) = (follow x a).bind (fun y => follow y b) := by
  induction a generalizing x with
  | nil => rfl
  | cons n a ih =>
    rw [List.cons_append,follow_cons,follow_cons,Option.bind_assoc]; simp only [ih]

theorem reach (gs : List Group) (e : ℕ) (h : Legal gs e) :
    ∃ c : Cut, follow point.val (path gs e) = some c.val.val ∧ c.val.val = encode gs e := by
  induction gs using List.reverseRecOn generalizing e with
  | nil =>
    refine ⟨⟨R5WEqualityWindow.term (e-1),R5WEqualityWindow.earlier _⟩,?_,?_⟩
    · change follow point.val [e-1] = _
      rw [follow_cons,R5WEqualityWindow.expand,Option.bind_some];rfl
    · change (R5WEqualityWindow.term (e-1)).val = _
      rw [R5WEqualityWindow.forest,Nat.sub_add_cancel h.1];rfl
  | append_singleton gs g ih =>
    obtain ⟨ep,pw,l⟩ := h
    have u := (l g (by simp)).1
    obtain ⟨pw',_,ord⟩ := List.pairwise_append.mp pw
    have old : Legal gs g.1 := ⟨by omega,pw',fun a m =>
      ⟨ord a m g (by simp),(l a (List.mem_append_left _ m)).2⟩⟩
    obtain ⟨b,r,v⟩ := ih _ old
    have a : b.val.val = ordinary (digits gs) (g.1-1+1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ g.1)];exact v
    have t := actual b _ _ g.2 a
    have k : path (gs ++ [g]) e =
        path gs g.1 ++ g.2 :: List.replicate (g.1-1-e) 0 := by
      simp only [path,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [k,follow_append,r,Option.bind_some,follow_cons,R5PointAnchor.expand,Option.bind_some]
    rw [encode,digits,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact zeros _ _ _ _ (by rw [show e+(g.1-1-e) = g.1-1 by omega];exact t)

theorem standard (gs : List Group) (e : ℕ) (h : Legal gs e) :
    follow point.val (path gs e) = some (encode gs e) ∧ BTBMS.IsStd (encode gs e) ∧
      encode gs e < point.val := by
  obtain ⟨c,a,r⟩ := reach gs e h
  rw [← r]; exact ⟨a,c.val.property,c.property⟩

end R5ZCheck.Chain
