import R5WChangesKeys

/-! Bounded same-exit tests on every layer, with the decoder's own
comparison. Both residuals include every body column. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WChanges
open R5WInternal R5WHistory R5WCode OneY.PairPTO.ACA Encodable Denumerable
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {n : Nat} (D : Decoder n) {f g h r : Raw.Func}

def Paid (s t k i : N) :=
  let a := child R s t k
  let b := raised R s t k i
  (∀ j ≤ mother R s t k i, Shift R (R.S i) (diff R (R.pair t i)) j) ∧
    Core R D a ∧ Core R D b ∧ W (indexOf D.compare.program) a b

def Check (x : N) := ∀ v < len R (index R x),
  let line := get R (index R x) v
  let b := R.left line
  let s := R.right line
  ∀ t < len R s, ¬ t < b → ∀ k < len R (get R s t), ∀ m < t, Parent R (get R s t) k m →
    ∀ i < t, ¬ i < b → Reaches R (query R s t k) m i →
      Answer R (get R s t) (R.S k) (reply R (query R s t k) i) → Paid R D s t k i

theorem paid_pr (s : Raw.PR f) (t : Raw.PR g) (k : Raw.PR h) (i : Raw.PR r) :
    Raw.PRPred (fun A z => Paid A D (f A z) (g A z) (h A z) (r A z)) := by
  have a := child_pr s t k
  have b := raised_pr s t k i
  have u := Raw.PR.id.left
  have w := (shift_pr (i.comp u).succ ((diff_pr.comp (t.pair i)).comp u) Raw.PR.id.right).allBound
    (mother_pr s t k i).succ
  refine (w.and ((core_pr D a).and ((core_pr D b).and (call_pr _ D.compare.bounded a b)))).of_iff ?_
  intro M _ _ Y B x
  simp only [Paid,B.left_pair,B.right_pair,B.s,B.M.lt_next_iff]

theorem check_pr : Raw.PRPred (fun A z => Check A D z) := by
  have u := Raw.PR.id.left
  have z := Raw.PR.id.right
  have line := get_pr (index_pr.comp u) z
  have s := line.right
  have c := get_pr (s.comp u) z
  have a := query_pr (s.comp u.left) u.right z
  have q := a.comp u.left
  have p := paid_pr D (s.comp u.left.left.left) u.left.left.right u.left.right z
  have ans := answer_pr (c.comp u.left.left) u.left.right.succ (respond_pr.comp (q.pair z))
  have step := ((z.lt (line.left.comp u.left.left.left)).neg.imp
    ((reaches_pr q u.right z).imp (ans.imp p))).allBound u.left.right
  have init := ((parent_pr (c.comp u.left) u.right z).imp step).allBound u.right
  have row := ((z.lt (line.left.comp u)).neg.imp (init.allBound (len_pr c))).allBound (len_pr s)
  refine (row.allBound (len_pr index_pr)).of_iff ?_
  intro M _ _ Y B x
  simp only [Check,reply,B.left_pair,B.right_pair]

open BTBMS BTBMS.Closure R4Validity R5KRank R4Forest
variable {E F : Forest} {π : Route} {p : Line} {i j k m : Nat}

theorem shift_lt {x y : Forest} {i j : Nat} (l : j ≤ i) (lt : relKey i x < relKey j y) :
    precedes (encode (enc x)) (encode (TBMSY.BTBMS.NER.Raw.raise (j+1) (i-j) (enc y))) := by
  have h : relKey i (BTBMS.Scan.shift j (i-j) y) = relKey j y := by
    have e := kappa_eq_E3 j (i-j) 1 j (Or.inr le_rfl) y
    rw [kappa_fix _ _ _ _ le_rfl,Nat.one_mul,Nat.add_sub_of_le l] at e
    exact e.symm
  rw [precedes,ofNat_encode,ofNat_encode,raise_enc,TBMS.Native.ExprLt,compare_enc]
  exact (Forest.lt_iff_cmp ..).mp ((relKey_lt_iff i _ _).mp (lt.trans_eq h.symm))

theorem answer_eq {a : ColAddr} {c : Col} {y : Nat} (h : E.colAt a = some c)
    (r : Answer StdM (encode (col c)) k y) : y = encode ((BTBMS.Scan.parents E a)[k]?) := by
  cases e : (BTBMS.Scan.parents E a)[k]? with
  | some q => exact (r.parent q).mpr ((parent_std h).mpr e)
  | none =>
    have bound := List.getElem?_eq_none_iff.mp e
    simp only [BTBMS.Scan.parents,h,Option.getD_some,List.length_map] at bound
    rcases r with ⟨lt,_⟩|⟨_,eq⟩
    · simp only [len_col,entries,List.length_map] at lt;exact (lt.not_ge bound).elim
    exact eq

theorem paid_std (std : IsStd E) (v : Context E π p F) (l : i < F.cols.length)
    (start : Parent StdM (get StdM (lineCode p F) (p.length+i)) k m) (h : j < i)
    (path : Reaches StdM (query StdM (lineCode p F) (p.length+i) k) m (p.length+j))
    (out : Answer StdM (get StdM (lineCode p F) (p.length+i)) (StdM.S k)
      (reply StdM (query StdM (lineCode p F) (p.length+i) k) (p.length+j))) :
    Paid StdM D (lineCode p F) (p.length+i) k (p.length+j) := by
  have src := std_inL std
  have atC := v.current (List.getElem?_eq_getElem l)
  rw [rowAt v l,parent_std atC] at start
  let A : Exit := ⟨E,src,⟨π,i⟩,member v l,k,m,start⟩
  have read := v.visible l
  have res : A.c.resolve 0 (p.length+j) = some ⟨π,j⟩ :=
    (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,h⟩,v.number j⟩
  rw [query_std v l,← v.number i] at path
  have route : A.reaches A.m (p.length+j) := by
    have y := (read.path src _ _ (BTBMS.Scan.parent_lt_num src.1 start) _).mp path
    rw [asks_cut atC] at y;exact y
  have hit : A.reply (p.length+j) = A.target := by
    rw [rowAt v l,query_std v l,reply_eq] at out
    have eq := answer_eq atC out
    rw [reply_std (v.number j) (by omega) (read _ _ res),← v.number i,asks_cut atC] at eq
    rw [Exit.reply,BTBMS.Scan.respEdge,res,Option.bind_some]
    exact encode_injective eq
  have lt := same_exit A std route hit res
  unfold blockKey at lt
  change relKey (ColAddr.num 0 ⟨π,i⟩) _ < relKey (ColAddr.num 0 ⟨π,j⟩) _ at lt
  rw [v.number,v.number] at lt
  refine ⟨fun _ _ => shift_std ..,core_std D _,core_std D _,?_⟩
  rw [D.compare.std,child_std src v l,raised,mother_std src v l h,diff_std,first_move]
  exact shift_lt (by omega : p.length+j ≤ p.length+i) lt

theorem check_std (std : IsStd E) : Check StdM D (encode (enc E)) := by
  intro z hz line b s t l h k _ m _ before i it hi path ans
  have g : ∃ π p F, Context E π p F ∧ b = p.length ∧ s = lineCode p F := by
    rw [len_std,index_cells,List.length_map] at hz
    obtain ⟨π,p,F,r,y⟩ := realized (List.getElem_mem hz)
    refine ⟨π,p,F,r,?_⟩
    simp only [b,s,line,get_std,index_cells,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem hz,Option.map_some,Option.getD_some,y,ticket]
    exact ⟨StdM.left_pair _ _,StdM.right_pair _ _⟩
  obtain ⟨π,p,F,r,eb,es⟩ := g
  rw [eb] at h hi
  rw [es,stack_length] at l
  obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
  obtain ⟨w,ew⟩ := Nat.exists_eq_add_of_le (not_lt.mp hi)
  rw [es,eu] at before
  rw [es,eu,ew] at path ans ⊢
  exact paid_std D std r (by omega) before (by omega) path ans

def comparison : Extra n where
  check A x := Check A D x
  pr := check_pr D
  std := by
    intro x h
    obtain ⟨E,rfl,std,_⟩ := R5WColors.descendants h
    exact check_std D std

theorem Check.read {x b s t k m i : N} (test : Check R D x) (seen : Listed R x b s)
    (ix : t < len R s) (lo : b ≤ t) (par : Parent R (get R s t) k m) (mt : m < t)
    (it : i < t) (bi : b ≤ i) (path : Reaches R (query R s t k) m i)
    (out : Answer R (get R s t) (R.S k) (reply R (query R s t k) i)) :
    (∀ j ≤ mother R s t k i, Shift R (R.S i) (diff R (R.pair t i)) j) ∧
      Core R D (child R s t k) ∧ Core R D (raised R s t k i) ∧
      Earlier R (child R s t k) (raised R s t k i) := by
  obtain ⟨v,l,eq⟩ := seen
  have h := test v l
  simp only [eq,R.left_pair,R.right_pair] at h
  obtain ⟨sh,a,d,f⟩ := h t ix lo.not_gt k par.1 m mt par i it bi.not_gt path out
  exact ⟨sh,a,d,(core_pair R D a d).mp f⟩

/-- All checks are made in the same history pass. -/
def extra (Q : Extra n) := (fullAudit n).and ((audit n).and ((comparison D).and Q))

theorem available (Q : Extra n) : ∃ (E : Decoder n) (T : R5KProgram.BitTest (good n)),
    Certified E T ∧ E.Linear ∧ Verified E (extra E Q) := by
  obtain ⟨B,T,c,l⟩ := R5WInternal.available n
  obtain ⟨E,_,_,eq,d,f,v,_⟩ := tighten B (extra B Q) c l
  refine ⟨E,T,d,f,?_⟩
  intro M _ _ Y A i ne ok
  obtain ⟨w,t⟩ := v A i ne ok
  refine ⟨w,fun j h => ?_⟩
  have r : EntryLT A E = EntryLT A B := by funext a b; rw [EntryLT,EntryLT,eq]
  simpa only [extra,Extra.and,comparison,Check,Paid,Core,WordLT,r,eq] using t j h
end
end R5WChanges
