import R5HighUpLocal
import R5HighFuseSolve

/-! 递归表作为谓词的旧部分离。只在旧参数固定时取迹。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighUp
open OmegaY.PTO.Gap Thin Reduct Function OneY.PairPTO.ACA.Second
open HeadClock.OldDef (Base Obj)
open BoundedDef HeadClock HullTriangle HullClosure
open R5HighAux.Old (Tables Oracle Stored Solves Code)
open R5HighFuse (Form Vec Within All Dom Club Legal Prev Terms Args PureDef Box Trace)
variable {K r m : ℕ} {B : Base} {T : Obj B → Oracle K r B} {P : Tables K r} {z : Obj B}

theorem clean (a : Obj B) (t : Oracle K r B) : R5HighFuse.Clean a (slice t) := by
  rintro _ _ _ d _ ⟨u,rfl,_⟩
  exact ⟨d,fun j => ord B.H _⟩

theorem storedAt (b : Ready B) (st : Stored B T) (sol : Solves P z (T z)) :
    Club (fun δ => let a := b.fuse.level δ
      Dom a z → ∀ W : Box a (K+2), ∃ g, W.Codes g (slice (T z))) := by
  obtain ⟨R,h⟩ := stages P
  refine (h b T z st sol).mono ?_
  intro δ d a mz W
  exact W.solvePrior B.H (f:=R) mz (readable st z) (clean _ _) (d mz)

/-- 有限个常量连同一个在旧集内变动的自由变量同时落入旧层。 -/
theorem cover (b : Ready B) (a : Obj B) {s : Obj B → Vec B.V m} (p : Args {id} s) :
    ∃ δ, ∀ x, Dom a x → Within (b.fuse.level δ) (s x) := by
  obtain ⟨u,h⟩ := b.fuse.above a
  have atOne (i) : ∃ t, ∀ x, Dom a x → Dom (b.fuse.level t) (s x i) := by
    rcases p i with e|⟨v,l⟩
    · have eq : (fun x => s x i) = id := e
      exact ⟨u,fun x m => (congrFun eq x).symm ▸ b.fuse.trans u _ h _ m⟩
    obtain ⟨v',g⟩ := b.fuse.above v
    exact ⟨v',fun x _ => (show v = s x i from (l x).symm) ▸ g⟩
  choose t ht using atOne
  letI : Nonempty (Cut B.H) := ⟨u⟩
  obtain ⟨δ,d⟩ := (Set.finite_range t).bddAbove
  exact ⟨δ,fun x l i => b.fuse.mono (d (Set.mem_range_self i)) (ht i x l)⟩

/-- 有限带表公式只准量化旧对象，允许任意有限个旧参数。 -/
def Expressed (t : Oracle K r B) (Q : Obj B → Prop) :=
  ∃ (m : ℕ) (f : Form (K+1) r m) (s : Obj B → Vec B.V m), Args {id} s ∧
    ∀ x, f.holds (All B.V) (slice t) (s x) ↔ Q x

theorem trace (b : Ready B) (st : Stored B T) (sol : Solves P z (T z)) {Q : Obj B → Prop}
    (p : Expressed (T z) Q) (a : Obj B) : Trace a Q := by
  obtain ⟨m,f,s,d,h⟩ := p
  obtain ⟨u,hu⟩ := cover b a d
  obtain ⟨v,hv⟩ := b.fuse.above z
  have c := (storedAt b st sol).both (Form.reflect b.fuse (readable st z) f)
  obtain ⟨δ,l,t,q⟩ := c.above b.fuse (max u v)
  let A := b.fuse.level δ
  obtain ⟨W⟩ := Box.existsBox B.H A (K+2)
  obtain ⟨g,e⟩ := t (b.fuse.mono ((le_max_right u v).trans l.le) hv) W
  let S := fun i => W.read (g i)
  have inner : PureDef (part B.V) {id} (fun x => f.holds (Dom A) S (s x)) := by
    refine Form.inner A (S := fun _ => S) f ?_ d
    intro Y Δ π w i t x t' x'
    exact W.read_def (Term.const _) t' x'
  obtain ⟨y,w⟩ := inner.trace B.H a
  refine ⟨y,fun x => (w x).trans (and_congr_right ?_)⟩
  intro mx
  have r : Within A (s x) := fun i => b.fuse.mono ((le_max_left u v).trans l.le) (hu x mx i)
  exact (f.congr e r).trans ((q _ r).symm.trans (h x))

variable {t : Oracle K r B} {Q : Obj B → Prop}

theorem Expressed.ofCode (p : Code K r) (s : Obj B → Vec B.V m) (e : ℕ → Fin m)
    (d : Args {id} s) (h : ∀ x, p.eval t (s x ∘ e) ↔ Q x) : Expressed t Q := by
  obtain ⟨f,l⟩ := asForm p e
  exact ⟨_,f,s,d,fun x => (l t _).trans (h x)⟩

theorem args_input (v : Vec B.V (K+1)) (z : Obj B) : Args {id} (fun x => assign v x z) := by
  intro i
  simp only [assign,R5HighAux.Old.inputs]
  split
  · exact Term.const _
  split
  · exact .inl rfl
  exact Term.const _

theorem Expressed.input (p : Code K r) (v : Vec B.V (K+1)) (z : Obj B)
    (h : ∀ x, p.eval t (R5HighAux.Old.inputs v x z) ↔ Q x) : Expressed t Q :=
  .ofCode p _ (clip K) (args_input v z) (fun x => by rw [assign_eq]; exact h x)

/-- 任意事件的局部测试只需读早历史。 -/
theorem Expressed.masked (i : Fin r) (p : Code K (i.val+1)) (u : R5HighAux.Old.Time K B)
    (z : Obj B) (h : ∀ x, p.eval (R5HighAux.Old.earlier t i u)
      (R5HighAux.Old.inputs (R5HighAux.Old.digits B u) x z) ↔ Q x) : Expressed t Q := by
  obtain ⟨q,l⟩ := R5HighAux.Old.removeMask i p Fin.val
  refine .input q (R5HighAux.Old.digits B u) z (fun x => (l t _ u ?_).trans (h x))
  funext j
  simp only [comp_apply,R5HighAux.Old.inputs,dif_pos j.isLt]

end R5HighUp
