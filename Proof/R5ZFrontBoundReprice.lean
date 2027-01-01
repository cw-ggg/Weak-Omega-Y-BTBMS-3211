import R5ZFrontBoundInduct

/-! 联合册可插入额外旧项与高头。只处理实际词内节点的重标。 -/
namespace R5ZFrontBound
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDescent (change_on changed inflation)
open R5ZLiftAcrossOrder (ordered included labels embed embed_lt)
open Named (Books)
set_option maxHeartbeats 2300000
variable {X : Type} [LinearOrder X] {F : Face X} {N : Names X} {A : LiftRun X} {S : X → Prop}
  {b c : Books X X} {w : List X} {h : Option X} {x y : X} {n : ℕ} {f : ℕ → ℕ}

/-- 本册的第 j 个高头，使用扩册中的位置。只需在实际连续源段上延长。 -/
theorem high_order (p : b.high.Pairwise (· < ·)) (q : c.high.Pairwise (· < ·))
    (s : b.high ⊆ c.high) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j < b.high.length,
      b.high[j]?.bind (Table.number c.high) = some (φ j) := by
  apply R5ZTipDescent.extend _ _ _ (fun _ _ _ _ i => embed_lt p q i)
  intro j i
  obtain ⟨_,_,e⟩ := embed s i
  exact ⟨_,e⟩

theorem reindex (a : F.Model N) (t : Tagged F.c b.old) (u : Tagged F.c c.old)
    (p : b.high.Pairwise (· < ·)) (q : c.high.Pairwise (· < ·))
    (o : b.old ⊆ c.old) (s : b.high ⊆ c.high) (r : Fresh F (names F h c) f) :
    ∃ g, Fresh F (names F h b) g ∧ ∀ i < b.old.length + b.high.length,
      (reprice F b c (F.c.tag i)).bind (restore F c f) = restore F b g (F.c.tag i) := by
  obtain ⟨φ,j,ord⟩ := high_order p q s
  refine ⟨f ∘ φ,⟨r.mono.comp j,?_⟩,?_⟩
  · intro i m
    apply lt_of_lt_of_le (r.above i ?_) (r.mono.monotone (Nat.zero_le _))
    exact List.mem_append.mpr ((List.mem_append.mp m).imp_left fun t' => o t')
  intro i l
  rw [reprice,a.ready.index,Option.bind_some,slot]
  split
  · next m =>
      have k := o (List.getElem_mem m)
      rw [List.getElem?_eq_getElem m,Option.bind_some,Table.number,if_pos k,Option.map_some,
        Option.bind_some,low a u (List.getElem?_idxOf k),low a t (List.getElem?_eq_getElem m)]
  next m =>
    rw [ord _ (by omega),Option.map_some,Option.map_some,Option.bind_some,high a,
      restore,R5ZTipDescent.change_tag a,spread,if_neg m,Function.comp_apply]

variable (a : Rules A F N S) (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
include a wf

theorem repriced (p : A.Cover N S F.real b w) (t : Tagged F.c b.old)
    (v : PriorCalls A F h (A.Level F n) b w)
    (u : Tagged F.c c.old) (q : c.old.Pairwise (· < ·)) (r : c.high.Pairwise (· < ·))
    (o : b.old ⊆ c.old) (s : b.high ⊆ c.high) (i : Occurs A w x)
    (e : F.rename (reprice F b c) x = some y) : J F h y ∧ A.Level F n y := by
  obtain ⟨f,freshC⟩ := fresh a.model (names F h c)
  obtain ⟨g,freshB,eq⟩ := reindex a.model t u p.high r o s freshC
  obtain ⟨z,run,j,_⟩ := v.actual g freshB _ i
  have oldx := (v.raw _ (.inr i)).2
  obtain ⟨d,m,l⟩ := i
  have sub : F.q.support x ⊆ A.site.q.support d := by
    rw [← a.query];exact a.sup.head (p.supply _ m) l
  have onx := (labels a.toSide p m q r o s).sub sub
  obtain ⟨real,track⟩ := a.model.law.forward oldx.fin.1 onx e
  have vy : F.Fin y := by
    refine ⟨real,?_⟩
    intro z' m'
    obtain ⟨_,_,e'⟩ := Table.memberRight (Table.map_iff.mp track) m'
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e'
    exact ⟨_,rfl⟩
  have mono := spread_mono a.model q u (freshC.sub (by intro _ m';exact List.mem_append_left _ m'))
  have ony := change_on a.model mono vy.2
  obtain ⟨z₁,r₁,_⟩ := a.model.law.run _ real _ ony
  have r₂ := a.model.law.compose _ oldx.fin.1 _ onx _ e _ ony _ r₁ (restore F b g) (by
    intro x' m'
    obtain ⟨_,lt,w'⟩ := (p.full _).mp (List.mem_flatMap.mpr ⟨_,m,sub m'⟩)
    rw [w',a.codec];exact eq _ lt)
  have same := Option.some.inj (r₂.symm.trans run)
  subst z₁
  exact ⟨⟨vy,fun k m' => lt_of_le_of_lt (inflation a.model wf mono vy r₁) (j.2 k m')⟩,
    a.inv n _ oldx _ onx _ e vy⟩

theorem union_left (p : A.Cover N S F.real b w) (t : Tagged F.c b.old)
    (v : PriorCalls A F h (A.Level F n) b w)
    (u : Tagged F.c c.old) (i : Occurs A w x)
    (e : F.rename (reprice F b (unionBook b c)) x = some y) : J F h y ∧ A.Level F n y := by
  refine repriced a wf p t v ?_ (ordered _) (ordered _) (included _ _).1 (included _ _).1 i e
  intro z m
  simp only [unionBook,List.mem_dedup,List.mem_insertionSort,List.mem_append] at m
  exact m.elim (t z) (u z)

theorem union_right (p : A.Cover N S F.real b w) (t : Tagged F.c b.old)
    (v : PriorCalls A F h (A.Level F n) b w)
    (u : Tagged F.c c.old) (i : Occurs A w x)
    (e : F.rename (reprice F b (unionBook c b)) x = some y) : J F h y ∧ A.Level F n y := by
  refine repriced a wf p t v ?_ (ordered _) (ordered _) (included _ _).2 (included _ _).2 i e
  intro z m
  simp only [unionBook,List.mem_dedup,List.mem_insertionSort,List.mem_append] at m
  exact m.elim (u z) (t z)
end R5ZFrontBound
