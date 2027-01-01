import R5ZHZYTraceClock

/-! 反射时随赋值保留当前行。参照 R5HighUpLocal，直接使用一维的 mask。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYTrace
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle HullClosure R5HighFuse
open OneY.PairPTO.ACA.Second BoundedDef
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {r m : ℕ}
  {Γ : Set (X → U)} {i : Fin r} {T : Tab H r} {f : Rules r} {z : Old V}

theorem masked_outer (t : Readable T) (p : Form 1 (i.val+1) m)
    (e : Fin 1 → Fin m) {s : X → Vec V m} (d : Terms Γ s) :
    Def V Γ (fun y => p.holds (All V) (mask (spread T) i (s y ∘ e)) (s y)) := by
  induction p generalizing X with
  | eq a b => exact eq_old_def (d a) (d b)
  | mem a b => exact mem_old_def (d a) (d b)
  | row j u x =>
    refine Def.and ?_ (external t (idx i j) (s:=fun y => s y ∘ u) (x:=fun y => s y x)
      (fun l => d (u l)) (d x))
    refine ((Def.constProp H.height (idx i j = i)).imp (Def.mem (d (u 0)) (d (e 0)))).congr ?_
    exact fun y => imp_congr_right fun _ => (prev_one (s y ∘ u) (s y ∘ e)).symm
  | neg _ ih => exact (ih e d).neg
  | and _ _ ih jh => exact (ih e d).and (jh e d)
  | ex p ih =>
    change Def V Γ (fun y => ∃ x, True ∧ p.holds (All V) (mask (spread T) i (s y ∘ e))
      (Fin.cons x (s y)))
    simp only [true_and]
    refine exOld H ?_
    intro Y Δ π w x u
    exact ih (Fin.succ ∘ e) (terms_cons (x:=x) (s:=s ∘ π) u (fun j => w.term (d j)))

theorem masked_reflect (B : Base H) (t : Readable T) (p : Form 1 (i.val+1) m)
    (e : Fin 1 → Fin m) : Club (fun δ => ∀ s, Within (B.level δ) s →
    (p.holds (All V) (mask (spread T) i (s ∘ e)) s ↔
     p.holds (Dom (B.level δ)) (mask (spread T) i (s ∘ e)) s)) := by
  induction p with
  | eq | mem | row => exact (Club.trivial H).mono (fun _ _ _ _ => Iff.rfl)
  | neg _ ih => exact (ih e).mono fun _ h _ m => not_congr (h _ m)
  | and _ _ ih jh => exact ((ih e).both (jh e)).mono fun _ h _ m => and_congr (h.1 _ m) (h.2 _ m)
  | @ex n p ih =>
    let P := fun (s : Vec V n) x => p.holds (All V) (mask (spread T) i (s ∘ e)) (Fin.cons x s)
    have d : Base.Test V P := by
      intro Y Δ s x a c
      exact masked_outer t p (Fin.succ ∘ e) (terms_cons (x:=x) c a)
    refine ((ih (Fin.succ ∘ e)).both (B.witness d)).mono ?_
    intro δ h s m
    constructor
    · rintro ⟨x,_,a⟩
      obtain ⟨y,l,c⟩ := h.2 _ m ⟨x,a⟩
      exact ⟨y,l,(h.1 _ (Form.cons_in l m)).mp c⟩
    rintro ⟨x,l,a⟩
    exact ⟨x,trivial,(h.1 _ (Form.cons_in l m)).mpr a⟩

theorem reflect (B : Base H) (t : Readable T) (sol : Solves f z T) :
    Club (fun δ => Dom (B.level δ) z → Solution (B.level δ) z (spread T) f) := by
  let e : Fin 1 → Fin 3 := fun _ => 0
  have c := Club.finite fun i => masked_reflect B t (f i) e
  refine c.mono ?_
  intro δ d mz i v x l mx
  obtain ⟨q,rfl⟩ : ∃ q : O H, v = vec q :=
    ⟨asOrd H (v 0) (l.2 0),funext fun j => congrArg v (Subsingleton.elim j 0)⟩
  have a := d i _ (input_in l.1 mx mz)
  rw [spread_at,sol i q x]
  exact a

theorem clean (a : Old V) (T : Tab H r) : Clean a (spread T) := by
  rintro _ s _ w _ ⟨q,h,_⟩
  refine ⟨w,fun j => ?_⟩
  rw [Subsingleton.elim j 0,← h]
  exact ord H q

theorem local_graph (B : Base H) (t : Readable T) (sol : Solves f z T) :
    Club (fun δ => Dom (B.level δ) z →
      ∃ W : Box (B.level δ) 2, ∃ g, W.Codes g (spread T)) := by
  refine (reflect B t sol).mono ?_
  intro δ e m
  exact solvePrior H m (external t) (clean _ _) (e m)

def Expressed (T : Tab H r) (P : Old V → Prop) :=
  ∃ n, ∃ p : Form 1 r (n+1), ∃ s : Vec V n,
    ∀ x, p.holds (All V) (spread T) (Fin.cons x s) ↔ P x

theorem expressed_outer (t : Readable T) {P : Old V → Prop} (p : Expressed T P) :
    Def V {old} P := by
  obtain ⟨_,f,s,h⟩ := p
  exact (f.outer (Γ:={old}) (H:=H) (external t) (terms_cons (x:=id) (s:=fun _ => s)
    (.inl rfl) (fun _ => Term.const _))).congr h

theorem trace (B : Base H) (t : Readable T) (sol : Solves f z T)
    {P : Old V → Prop} (p : Expressed T P) (a : Old V) : Trace a P := by
  obtain ⟨n,g,s,h⟩ := p
  obtain ⟨u,hu⟩ := B.above a
  obtain ⟨v,hv⟩ := B.above z
  choose w hw using fun i => B.above (s i)
  letI : Nonempty (Cut H) := ⟨u⟩
  obtain ⟨w',lw⟩ := (Set.finite_range w).bddAbove
  have c := (local_graph B t sol).both (Form.reflect B (external t) g)
  obtain ⟨δ,l,b,d⟩ := c.above B (max (max u v) w')
  obtain ⟨m,k⟩ := max_lt_iff.mp l
  obtain ⟨i,j⟩ := max_lt_iff.mp m
  obtain ⟨W,G,e⟩ := b (B.mono j.le hv)
  have r : Within (B.level δ) s := fun x => B.mono ((lw (Set.mem_range_self x)).trans k.le) (hw x)
  have sub : ∀ x, Dom a x → Dom (B.level δ) x := B.trans δ _ (B.mono i.le hu)
  obtain ⟨b',h'⟩ := e.trace H g s r a sub
  exact ⟨b',fun x => (h' x).trans (and_congr_right fun q =>
    (d _ (Form.cons_in (sub x q) r)).symm.trans (h x))⟩
end R5ZHZYTrace
