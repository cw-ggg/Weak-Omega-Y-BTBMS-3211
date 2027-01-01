import R5ZStableYPlain
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5Z.Letter hiding Stop High
open R5Z.Letter.SupportY (owner)
open R5Z.Outer.Y (State initial delta advance star hidden)
variable {w u t h d pre v x r z : Word} {g : Zones} {ds es ys xs bs : Blocks} {m n j : ℕ} {s : Tree}

theorem subset_topped : ds ⊆ topped v ds := by
  rw [topped];split
  · exact List.Subset.refl _
  cases ds with
  | nil => simp
  | cons => rw [addCap];split <;> simp

theorem reading (a : RealHead w) (p : promote w = some (book w,bs)) (i : LettersOK bs) :
    ∃ u v ys xs ds, Stage w u v ys xs ∧ Pairs xs ds ∧ bs = topped v ds := by
  obtain ⟨_,_,_,_,q⟩ := stage a
  obtain ⟨ds,f,_,_,_,_,_,g⟩ := read_stage q
  obtain rfl := (Prod.mk.inj (Option.some.inj (p.symm.trans g))).2
  refine ⟨_,_,_,_,_,q,?_,rfl⟩
  have l : LettersOK ds := fun _ m => i _ (subset_topped m)
  clear * - f l
  induction f with
  | nil => exact .nil
  | cons h _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp l
    exact .cons ⟨h.2.1,a⟩ (ih b)

theorem budget (a : Stage w u v ys xs) (p : Pairs xs ds) :
    visible w = visible (cap v) + weight ds + extra (atHead true w) := by
  rw [charged_size a,(upper_split a p).2.1]

theorem tieStable (a : Stage w u v ys xs) (p : Pairs xs ds) (m : d ∈ topped v ds)
    (i : Internal d) (y : h ∈ Named.heads (tree d)) (l : rank w ≤ rank h) :
    stable w = true ∧ (book w).high = [] ∧ topped v ds = [h] ∧ compress w = some h := by
  have b := budget a p
  have z := (upper_split a p).2.2
  have r := (treeSize i y).2
  have g : visible w ≤ visible d := le_of_not_gt fun k => l.not_gt (rank_lt (r.trans_lt k))
  rcases R5ZRaisedY.member m with q|⟨n,rfl⟩
  · have j : visible d ≤ weight ds := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem q)
    omega
  have hv := (hat_data a.high (by decide)).1
  have real : RealHead (cap v) := ⟨i,_,rfl,fun _ k => (by decide : 6 < 7).trans (hv _ k)⟩
  rw [head_only real,List.mem_singleton] at y;subst h
  have ex : extra (atHead true w) = 0 := by omega
  have j : LettersOK ds := fun _ k => R5ZYFirst.native_iff.mp ((pairs p).2.2.2.1 _ k)
  have de : ds = [] := by by_contra t;have := weight_pos j t;omega
  have xe : xs = [] := by subst ds;cases p;rfl
  have eq := a.eq;rw [xe,List.flatten_nil,List.append_nil] at eq;subst u
  have c := (plain_rename a ex).1
  have k := renamed_rank a.head (lower_increasing a.head.1) c
  have bottom : bit (cap v) = false := (changed_star a.high).2
  have w0 : bit w = false := by
    rw [rank,rank,bottom] at l
    cases y : bit w with
    | false => rfl
    | true => rw [y] at l;simp [Bool.toNat] at l;omega
  have q : bit (4 :: v) = false := k.2.2.1.trans w0
  have e : cap v = 4::v := congrArg (List.cons 4) ((changed_star a.high).1.mpr q)
  refine ⟨k.2.2.2.2.symm.trans (stable_iff.mpr ⟨n,a.high,q⟩),(plain_book a.head.1 ex).1,?_,by rw [e];exact c⟩
  rw [de,topped,if_neg n];rfl

def Calls (w : Word) (bs : Blocks) (h : Word) :=
  h ∈ (book w).high ∨ ∃ d ∈ bs, h ∈ Named.heads (tree d)

theorem descend (a : RealHead w) (n : stable w = false) (p : promote w = some (book w,bs))
    (i : LettersOK bs) (k : Calls w bs h) : RealHead h ∧ rank h < rank w := by
  rcases k with k|⟨d,m,y⟩
  · obtain ⟨h,_,_,b⟩ := highRank a k;exact ⟨h,b⟩
  obtain ⟨_,_,_,_,_,q,f,rfl⟩ := reading a p i
  exact ⟨(treeSize (i d m) y).1,lt_of_not_ge fun l => Bool.false_ne_true
    (n.symm.trans (tieStable q f m (i d m) y l).1)⟩

theorem self_of_stable (a : RealHead w) (s : stable w = true) :
    (book w).high = [] ∧ (book w).old = supportLeaves w ∧
    ∃ d, compress w = some d ∧ promote w = some (book w,[d]) := by
  have e := stable_empty a s
  obtain ⟨h,o⟩ := plain_book a.1 e
  obtain ⟨_,_,_,_,q⟩ := stage a
  have b := (plain_rename q e).1
  have z := (renamed_rank a (lower_increasing a.1) b).2.2.2.2
  obtain ⟨n,j,k⟩ := stable_iff.mp (z.trans s)
  obtain ⟨r,_,f⟩ := q.single j.1
  rw [f.mpr ⟨n,k⟩] at r
  exact ⟨h,o,_,b,r⟩

theorem singleton (a : RealHead w) (p : promote w = some (book w,[d])) (r : RealHead d)
    (e : rank d = rank w) : stable w = true := by
  by_contra n
  have j := descend a (Bool.eq_false_iff.mpr n) p (List.forall_mem_singleton.mpr r.1)
    (h:=d) (.inr ⟨_,List.mem_cons_self,by rw [head_only r];simp⟩)
  exact j.2.ne e

/-- 实际程序中的旧叶嵌入以本头计价所得旧册为准。 -/
theorem stable_promote (a : RealHead w) : stable w = true ↔
    ∃ d, promote w = some (book w,[d]) ∧ rename (Codec.words.low (book w).old) w = some d := by
  constructor
  · intro s
    obtain ⟨_,e,d,c,p⟩ := self_of_stable a s
    exact ⟨d,p,by rw [e];exact c⟩
  rintro ⟨d,p,r⟩
  obtain ⟨_,_,_,_,q⟩ := stage a
  obtain ⟨v,e,_⟩ := a.2
  have k := low_order (trace_stage q e).1
  have f := renamed_rank a (R5ZRenameY.restrict k (fun _ _ y => y.2)) r
  exact singleton a p f.1 f.2.2.2.1

theorem stable_compress (a : RealHead w) : stable w = true ↔
    ∃ d, compress w = some d ∧ promote w = some (book w,[d]) := by
  refine ⟨fun k => (self_of_stable a k).2.2,?_⟩
  rintro ⟨d,c,p⟩
  have f := renamed_rank a (lower_increasing a.1) c
  exact singleton a p f.1 f.2.2.2.1

theorem literalSelf (a : RealHead w) : promote w = some (book w,[w]) ↔
    stable w = true ∧ compress w = some w := by
  constructor
  · intro p
    have s := singleton a p a rfl
    obtain ⟨d,c,g⟩ := (stable_compress a).mp s
    have e := (Prod.mk.inj (Option.some.inj (g.symm.trans p))).2
    obtain rfl := (List.cons.inj e).1;exact ⟨s,c⟩
  rintro ⟨s,c⟩
  obtain ⟨d,g,p⟩ := (stable_compress a).mp s
  obtain rfl := Option.some.inj (g.symm.trans c);exact p
end R5ZStableY
