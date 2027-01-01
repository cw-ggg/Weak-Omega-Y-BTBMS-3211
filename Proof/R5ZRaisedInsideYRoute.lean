import R5ZRaisedInsideYPacket
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZRaisedInsideY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks} {book : Books}

structure Parcel (s t : Expr) (book : Books) (i j x y b a : ℕ) (ds : Blocks) (z w : Word) : Prop where
  left : Region s i x b
  right : Grip t j y a
  paid : Paid book (ds,z) w
  valid : R5ZZoneYRun.Valid true (num s.val b) ds z
  marked : (code s) second 2 b
  eq : num s.val b = num t.val a
  old : part t j y = lowOut (num t.val a) w
  move : ∀ {u : Expr} {r d : ℕ}, Prediction (code s) (code u) r d → 2 ≤ r → r < i →
    7 ≤ num u.val (push r d b) → part u (i+d) (x+d) = emit (.hole (num u.val (push r d b)) ds z)

theorem grip_free (q : Grip t j y a) (l : j ≤ i) (k : i < y) (m : y ≤ x) : ¬ (code t).Touch i x := by
  intro v;exact q.exit ((code_order _).interval ((q.hold _ l k).trans v) (q.peak.left.trans q.end_lt) m)

theorem make_parcel (h : Input s) (h' : Input t) (cl : Clean s (fullHead pre).length)
    (p : Paid book (ds,z) w) (v : R5ZZoneYRun.Valid true m ds z) (m₀ : 7 ≤ m)
    (o : owner (fullHead pre) (leading m ds) = some m) (o' : owner (fullHead post) (m+1) = some m)
    (u₀ : 4 ∈ pre) (e : s.val = fullHead pre ++ emit (.hole m ds z) ++ tail)
    {last : Word} (e' : t.val = fullHead post ++ lowOut m w ++ last)
    (stop : R5ZZoneYRun.Stop m tail) (stop' : R5ZZoneYRun.Stop m last) :
    ∃ b a, Parcel s t book (fullHead pre).length (fullHead post).length
      (fullHead pre ++ emit (.hole m ds z)).length (fullHead post ++ lowOut m w).length b a ds z w := by
  obtain ⟨a,g,r⟩ := grip_at h'.strong.toThin o' List.mem_cons_self
    (fun _ i => (by omega : 2 < m).trans ((low_out p.point m).1 _ i)) e' p.point p.2.1 stop'
  obtain ⟨l,f⟩ := v.data.2.1
  obtain ⟨n,q,u,_⟩ := owner_data u₀ (by have := lead_range m ds;omega : 4 < leading m ds)
  obtain rfl := Option.some.inj (u.symm.trans o)
  have e₀ := e;rw [f,List.append_assoc,List.cons_append] at e₀
  obtain ⟨b,y,k,d,_,j⟩ := owner_at q (z:=[1,2]) e₀ (by decide)
  have b₀ : 2 < b := by
    by_contra! h₀
    rcases h₀.eq_or_lt with rfl|y'
    · have := h.four;omega
    have eq : b = 1 := by omega
    obtain ⟨_,s₀⟩ := h.strong.start
    rw [eq,show num s.val 1 = 2 by rw [s₀];rfl] at d;omega
  have reg : Region s (fullHead pre).length (fullHead pre ++ emit (.hole n ds z)).length b := by
    have live := v.data.1;rw [f] at live e ⊢
    exact region b₀ e k d j live stop
  refine ⟨b,a,reg,g,p,d.symm ▸ v,cl b₀ k le_rfl reg.first.path,d.trans r.symm,by rw [r];exact part_eq e',?_⟩
  intro u r d' pred rl ri hi
  exact packet_copy h pred rl b₀ d m₀ hi v.point stop ri k
    (fun _ _ l b y => cl.clear h l (b.trans_lt k) y) v.pieces j e

/-- 两份原生词从物理位置 i,j 开始的对齐。f,g 只枚举保留点，越过整片时不增计数。 -/
inductive Route (s t : Expr) (book : Books) : ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop where
  | done : Route s t book (len s) (len t) 0 (len s + ·) (len t + ·)
  | keep {i j n : ℕ} {f g : ℕ → ℕ} (eq : num s.val i = num t.val j)
      (mark : 2 < i → (code s) second 2 i)
      (trace : 2 ≤ i → Trace book (s.val.take (i+1)) (s.val.drop (i+1)) (t.val.drop (j+1)))
      (rest : Route s t book (i+1) (j+1) n f g) :
      Route s t book i j (n+1) (extend i f) (extend j g)
  | hole {i j x y b a n : ℕ} {ds : Blocks} {z w : Word} {f g : ℕ → ℕ} (cell : Parcel s t book i j x y b a ds z w)
      (rest : Route s t book x y n f g) : Route s t book i j n f g

theorem trace_after (e : s.val = pre ++ m::w) (f : t.val = post ++ m::z)
    (p : Trace book (pre ++ [m]) w z) :
    Trace book (s.val.take (pre.length+1)) (s.val.drop (pre.length+1)) (t.val.drop (post.length+1)) := by
  rw [e,f,List.take_add,List.take_left,List.drop_left,←List.drop_drop,←List.drop_drop (j:=post.length),List.drop_left,List.drop_left];exact p

theorem route (h : Input s) (h' : Input t) (v : Trace book (fullHead pre) w z)
    (u₀ : 4 ∈ pre) (cl : Clean s (fullHead pre).length) (hi : Above 4 w)
    (agree : Agree (fullHead pre) (fullHead post) w)
    (e : s.val = fullHead pre ++ w) (e' : t.val = fullHead post ++ z) :
    ∃ n f g, Route s t book (fullHead pre).length (fullHead post).length n f g := by
  generalize cc : fullHead pre = c at v
  induction v generalizing pre post with
  | done =>
    rw [List.append_nil] at e e'
    rw [←cc,←e,←e'];exact ⟨_,_,_,.done⟩
  | @keep c i m w z o l rest ih =>
    subst c
    have bit := cl.keep h u₀ (hi _ List.mem_cons_self) o l e
    have eq : (fullHead (pre ++ [i])).length = (fullHead pre).length+1 := by simp [fullHead]
    have clean : Clean s (fullHead (pre ++ [i])).length := by
      rw [eq];intro x y a b d k
      rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|b
      · exact bit
      exact cl a b (by omega) k
    obtain ⟨n,f,g,q⟩ := ih (post:=post ++ [i]) (List.mem_append_left _ u₀) clean (fun _ m => hi _ (.tail _ m))
      (agree.keep _) (by rw [e];simp [fullHead]) (by rw [e'];simp [fullHead]) rfl
    rw [List.length_append,List.length_singleton,show (fullHead (post ++ [i])).length = (fullHead post).length+1 by simp [fullHead]] at q
    exact ⟨_,_,_,.keep ((at_append e).trans (at_append e').symm) (fun _ => bit) (fun _ => trace_after e e' rest) q⟩
  | @hole c m ds w y u z p l v o stop stop' rest ih =>
    subst c
    rw [←List.append_assoc] at e e'
    obtain ⟨w₁,j⟩ := v.data.2.1
    have a := v.data.1
    rw [j,List.cons_append] at agree;rw [j] at a
    have b := (low_out p.point m).1
    have r := lead_range m ds
    have o' := (agree _ rfl _ r.1).symm.trans (owner_lower o (Nat.lt_succ_self _) r.1)
    obtain ⟨_,_,cell⟩ := make_parcel h h' cl p v l o o' u₀ e e' stop stop'
    have same : Agree (fullHead pre ++ emit (.hole m ds w)) (fullHead post ++ lowOut m y) u := by
      rw [j];exact (show Agree _ _ (leading m ds :: w₁) from agree).hole a b stop
    obtain ⟨n,f,g,q⟩ := ih (pre:=pre ++ emit (.hole m ds w)) (post:=post ++ lowOut m y) (List.mem_append_left _ u₀)
      (cl.after e v.data.1 stop) (above_append.mp hi).2 same e e' rfl
    exact ⟨_,_,_,.hole cell q⟩

end R5ZRaisedInsideY
