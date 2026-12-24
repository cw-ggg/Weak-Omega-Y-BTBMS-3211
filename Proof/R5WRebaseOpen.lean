import R5WRebaseActual

/-! Reduce the open residual to pointwise readings of the cut root and of
whole columns. No comparison of keys, suffixes or lists is assumed here. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WRebase
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WCode R5WInternal R5WPool R5WBranches R5WFreeze R5WRead R5WBlocks
open R5WKeys (Complete TextOrder Parts lengthAt sheet has rise parent expr column)
open R5WChanges (Diff)
noncomputable section
variable {U X K A T : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder K] [LinearOrder A] [LinearOrder T]
  {m : Nat} {D : Decoder m} {d : Num V → Num V} {p : Parts H A T} {ord : TextOrder R H A}
  {x y : Old V} {f g B i j k : Num V} {r : O H → Num V}

abbrev headAt (H : HeadData V) (x : Old V) (i k : Num V) := parent R H x (R5WInternal.add R i k)

structure Spelling (H : HeadData V) (x : Old V) (i f B : Num V) (r : O H → Num V) : Prop where
  size : ∀ k, k < len R (rootCode R H x f B) ↔ R5WInternal.add R i k < lengthAt R H x
  entry : ∀ k < len R (rootCode R H x f B),
    let u := get R (rootCode R H x f B) k
    R.left u = R.S (r (headAt R H x i k)) ∧ Occ R x (limit R H x) (headAt R H x i k) ∧
    Printed R H x r B (rise R (address R H x) (R5WInternal.add R i k)) (expr R (R.right u))
  body : ∀ k, has R (address R H x) k → Printed R H x r B (sheet R (address R H x) k)
      (column R (paintAt R H x f B k))

abbrev suffix (p : Parts H A T) (x : Old V) (i : Num V) := R5WKeys.suffix R H p.height x i

variable (e : Complete R ord p) (s : Colours R D d) (h : Increases R H x y r)
    (l : Spelling R H x i f B r) (u : Spelling R H y j g B r)

include e l in
theorem Spelling.live (t : k < len R (rootCode R H x f B)) :
    suffix R p x i k = ↑(toLex (headAt R H x i k,ord.weight x (rise R (address R H x) (R5WInternal.add R i k)))) := by
  rw [suffix,R5WKeys.suffix,R5WKeys.cell,if_pos ((l.size k).mp t),e.top];rfl

include l in
theorem Spelling.empty (p : Parts H A T) (t : ¬k < len R (rootCode R H x f B)) : suffix R p x i k = ⊥ := by
  rw [suffix,R5WKeys.suffix,R5WKeys.cell,if_neg (mt (l.size k).mpr t)]

include e h l u

omit e in
theorem Spelling.same_name (a : k < len R (rootCode R H x f B)) (b : k < len R (rootCode R H y g B))
    (q : R.left (get R (rootCode R H x f B) k) = R.left (get R (rootCode R H y g B) k)) :
    headAt R H x i k = headAt R H y j k := by
  have eq := R.succ_injective ((l.entry k a).1.symm.trans (q.trans (u.entry k b).1))
  exact le_antisymm (le_of_not_gt fun t => eq.symm.not_lt (h _ (.inr (u.entry k b).2.1) _ t))
    (le_of_not_gt fun t => eq.not_lt (h _ (.inl (l.entry k a).2.1) _ t))

theorem Spelling.same_entry (a : k < len R (rootCode R H x f B)) (b : k < len R (rootCode R H y g B))
    (q : get R (rootCode R H x f B) k = get R (rootCode R H y g B) k) : suffix R p x i k = suffix R p y j k := by
  rw [l.live R e a,u.live R e b,Spelling.same_name R h l u a b (congrArg R.left q),
    equal_weight R (ord := ord) h (l.entry k a).2.2 (u.entry k b).2.2 (by rw [q])]

theorem Spelling.equal (q : rootCode R H x f B = rootCode R H y g B) : suffix R p x i = suffix R p y j := by
  funext k
  by_cases t : k < len R (rootCode R H x f B)
  · exact Spelling.same_entry R e h l u t (by rwa [← q]) (by rw [q])
  rw [l.empty R p t,u.empty R p (by rwa [← q])]

include s

theorem Spelling.less (q : EarlierCol R D (rootCode R H x f B) (rootCode R H y g B)) :
    Diff (suffix R p x i) (suffix R p y j) := by
  obtain ⟨_,k,b,pre,t⟩ := q
  refine ⟨k,fun n nlt => Spelling.same_entry R e h l u
    (nlt.trans_le (t.elim Eq.le fun w => w.1.le)) (nlt.trans b) (pre _ nlt),?_⟩
  rw [u.live R e b]
  rcases t with t|⟨a,z⟩
  · rw [l.empty R p t.not_lt];exact WithBot.bot_lt_coe _
  rw [l.live R e a]
  apply WithBot.coe_lt_coe.mpr
  apply Prod.Lex.lt_iff.mpr
  rcases z with lt|⟨eq,lt⟩
  · have v := (succ_lt R).mp (((l.entry _ a).1).symm.trans_lt (lt.trans_eq (u.entry _ b).1))
    left; simp only [ofLex_toLex]
    exact lt_of_not_ge fun t => t.eq_or_lt.elim (fun k => v.ne (congrArg _ k.symm))
      (fun k => v.not_gt (h _ (.inr (u.entry _ b).2.1) _ k))
  exact .inr ⟨Spelling.same_name R h l u a b eq,
    less_weight R h (l.entry _ a).2.2 (u.entry _ b).2.2 ((s.flat _ _).1 lt)⟩

theorem Spelling.roots : Roots R D p x i f y j g B := by
  have lt := Spelling.less R e s h l u
  have gt := Spelling.less R e s (x := y) (y := x) (r := r) (fun _ v => h _ v.symm) u l
  have eq := Spelling.equal R e h l u
  have excl : ¬ Diff (suffix R p x i) (suffix R p y j) ∨ ¬ Diff (suffix R p y j) (suffix R p x i) :=
    or_iff_not_imp_left.mpr fun a b => R5WKeys.diff_irrefl _ (R5WKeys.diff_trans (not_not.mp a) b)
  refine ⟨⟨eq,fun z => ?_⟩,⟨lt,fun z => ?_⟩⟩
  · have t := s.tri (rootCode R H x f B) (rootCode R H y g B)
    change suffix R p x i = suffix R p y j at z
    rw [z] at lt gt
    exact (t.resolve_left (mt lt (R5WKeys.diff_irrefl _))).resolve_right (mt gt (R5WKeys.diff_irrefl _))
  change Diff (suffix R p x i) (suffix R p y j) at z
  exact (s.tri _ _).resolve_right (fun v => v.elim (fun a => (R5WKeys.diff_irrefl _) (eq a ▸ z))
    (mt gt (excl.resolve_left (not_not.mpr z))))

variable {n : Nat} {P : R5WChart.Source H n X} {M : Five H (n+2)}
  {S : R5WChart.Scan P M} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {v : Num V → Old V} {ad : Admissible H v} {keys : Keys V K}
  {w : U} {flag : Old V → Bool} {z t b : Num V}

omit l u in
theorem from_spelling (m : Matches R names ad S keys F) (read : R5WKeys.Reads R p keys)
    (left : loc R (address R H x) = z) (right : loc R (address R H y) = t)
    (hx : col R (address R H x) < len R (word R (address R H x)))
    (hy : col R (address R H y) < len R (word R (address R H y)))
    (a : Spelling R H x (S.cut F.first x) f (R.S b) r)
    (c : Spelling R H y (S.cut F.first y) g (R.S b) r) :
    Open R D (firstAt F w) flag z f t g b x y := by
  intro _ _ _
  have p := columns_of_printed R s h a.body c.body ord
  rw [← left,← right,firstAt,actual_key m,actual_key m]
  exact p.open_key R e read (Spelling.roots R e s h a c) hx hy
end
end R5WRebase
