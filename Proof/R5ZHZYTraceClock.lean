import R5ZHZYTracePrefix

/-! 沿用 Bare.Endpoint 的局部时钟和相容的层历史，块内按最小失败推进。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYTrace
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5HighFuse
open OneY.PairPTO.ACA.Second BoundedDef Bare Bare.Endpoint
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open PacketTower (Family)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {r : ℕ}
  {c i j k u z g : U} {L : U → U} {b : Fin r} {q x y : O H}

namespace Job
variable (J : Job H r)

def Done (S : Plan H b.val (mark q) c) (L : U → U) (x : O H) :=
  ∃ i, Mem V i c ∧ S.Tick (mark x) i ∧
    ∃ j, Mem V j c ∧ Levels.Before V i j ∧
    ∃ k, Mem V k c ∧ Levels.Before V j k ∧ J.Has (L k) b x

theorem done_small (S : Plan H b.val (mark q) c) (F : Family V c g z L) :
    Def V {mark} (J.Done S L) := by
  let Γ : Set (O H → U) := {mark}
  have a : Term Γ (mark (H:=H)) := .inl rfl
  let m := Map.fst Γ (id : U → U)
  let n := Map.fst (up Γ (id : U → U)) (id : U → U)
  let p := Map.fst (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  let o := Map.fst (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  let α := Term.snd Γ (id : U → U)
  let β := Term.snd (up Γ (id : U → U)) (id : U → U)
  let γ := Term.snd (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  let δ := Term.snd (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  have w := PacketTower.exists_mem (Term.const c) ((S.small (m.term a) α).and
    (PacketTower.exists_mem (Term.const c) ((RowRec.before_small (n.term α) β).and
    (PacketTower.exists_mem (Term.const c) ((RowRec.before_small (p.term β) γ).and
    (PacketTower.atLevel H g γ
      (forget (J.has_small (u:=Prod.snd) (q:=Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst)
        b (.inl δ) (.inl (((m.trans n).trans (p.trans o)).term a))))))))))
  apply w.congr
  intro x
  constructor
  · rintro ⟨i,mi,l,j,mj,e,k,mk,v,a,h,y⟩
    exact ⟨i,mi,l,j,mj,e,k,mk,v,(F.iff (.inl mk)).mp h ▸ y⟩
  rintro ⟨i,mi,l,j,mj,e,k,mk,v,y⟩
  exact ⟨i,mi,l,j,mj,e,k,mk,v,_,(F.iff (.inl mk)).mpr rfl,y⟩

theorem earlier (S : Plan H b.val (mark q) c) (F : Family V c g z L)
    (e : S.Tick (mark x) i) (l : y < x) (d : J.Done S L y) : J.Has (L i) b y := by
  obtain ⟨u,_,h,j,mj,a,k,mk,f,w⟩ := d
  obtain ⟨lim,_,m⟩ := S.lim e
  have v := lim.up H F.run.1 m (S.inc h e l) mj a
  exact J.lift w (F.nested H _ _ (lim.up H F.run.1 m v mk f) (.inl m))

def Witness (b : Fin r) (q : O H) := ∃ c g z,
  Clock V H.height H.omega (b.val+1) (mark q) c ∧ Levels.History.Runs V c g z ∧ J.Has z b q

theorem nested (F : Family V c g z L) {b' : Fin r}
    (S : Plan H b.val (mark q) c) (e : S.Tick (mark x) i) (lt : b' < b)
    (d : J.Witness b' y) : J.Has (L i) b' y := by
  obtain ⟨t,k,u,h,r,w⟩ := d
  have mi := (S.lim e).2.2
  have mt := S.prev e lt h
  obtain ⟨v,a,rr⟩ := r.2.2.2.2
  have same := Levels.History.coherent H r F.run (.inr rfl) (.inl (F.run.1.1 _ mi _ mt))
  have l := F.unique ((same _ _ _).mp rr)
  rw [l] at w
  exact J.lift w (F.nested H _ _ mt (.inl mi))

theorem at_clock (clock : Clock V H.height H.omega (b.val+1) (mark q) c)
    (run : Levels.History.Runs V c g z) (anc : ∃ v t, Levels.Row V g H.height H.carrier v t)
    (prev : ∀ j < b, ∀ y, J.Witness j y) : J.Has z b q := by
  obtain ⟨S⟩ := plan clock
  obtain ⟨L,F⟩ := PacketTower.family H run
  obtain ⟨_,_,rr⟩ := anc
  have head := (F.unique rr).symm
  have done : J.Done S L q := by
    by_contra no
    let fail := fun x : O H => x ≤ q ∧ ¬ J.Done S L x
    have defn : Def V {mark} fail :=
      (le_mark (Γ:={mark (H:=H)}) (x:=id) (y:=fun _ => q) (.inl rfl) (Term.const _)).and (J.done_small S F).neg
    obtain ⟨x,⟨l,f⟩,good⟩ := least_ord defn ⟨q,le_rfl,no⟩
    obtain ⟨i,e⟩ := S.total (t:=mark x) (l.lt_or_eq.imp (fun p => p) (congrArg mark))
    obtain ⟨j,k,mj,p,mk,t⟩ := S.room e
    obtain ⟨lim,hi,mi⟩ := S.lim e
    have G := gate F H head (.inl mk) p t hi lim
    refine f ⟨i,mi,e,j,mj,p,k,mk,t,J.build G ?_⟩
    intro a y w
    replace w := Prod.Lex.lt_iff.mp w
    change a < b ∨ a = b ∧ y < x at w
    rcases w with h|⟨rfl,h⟩
    · exact J.nested F S e h (prev _ h _)
    exact J.earlier S F e h (Classical.byContradiction fun n => good _ h ⟨h.le.trans l,n⟩)
  obtain ⟨_,_,_,_,_,_,k,mk,_,w⟩ := done
  obtain ⟨_,_,r⟩ := run.2.2.2.2
  rw [F.unique r]
  exact J.lift w (F.nested H _ _ mk (.inr rfl))

theorem complete (L : LocalSupply H (r+1)) :
    ∃ u, Readable (J.pool u) ∧ Solves J.f J.z (J.pool u) := by
  obtain ⟨u,s⟩ := L
  have each (b : Fin r) (q : O H) : J.Witness b q ∧ J.Has u b q := by
    induction b using WellFoundedLT.induction generalizing q with
    | ind b ih =>
      obtain ⟨c,g,z,clock,run,anc,sub⟩ := s _ b.isLt _ q.property
      have p := J.at_clock (b:=b) (q:=q) clock run anc (fun j h y => (ih j h y).1)
      exact ⟨⟨_,_,_,clock,run,p⟩,J.lift p sub⟩
  exact ⟨u,J.readable_pool u,fun i y => J.step (each i y).2⟩
end Job

theorem recursion (g : Global H (r+1)) (f : Rules r) (z : Old V) :
    ∃ T : Tab H r, Readable T ∧ Solves f z T := by
  obtain ⟨n⟩ := labels H r
  let J : Job H r := ⟨n,f,z⟩
  obtain ⟨u,d,h⟩ := J.complete g.localSupply
  exact ⟨J.pool u,d,h⟩
end R5ZHZYTrace
