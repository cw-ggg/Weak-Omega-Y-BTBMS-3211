import R5ZFrontBoundNames

namespace R5ZFrontBound
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDescent (change change_on changed plain)
open R5ZLiftAcrossOrder (ordered included labels)
open Named (Books)
set_option maxHeartbeats 2200000
variable {X : Type} [LinearOrder X] {F : Face X} {N : Names X} {A : LiftRun X} {S : X → Prop}
  {b c : Books X X} {w : List X} {f : ℕ → ℕ} {x y k d : X}

/-- 只测试升层首根的真实实现。空词时条件为空。 -/
def Root (A : LiftRun X) (F : Face X) (b : Books X X) (w : List X) (f : ℕ → ℕ) (k : X) :=
  ∀ z ∈ R5ZTipDepth.top A w, ∃ y, F.rename (restore F b f) z = some y ∧ y < k

omit [LinearOrder X] in
theorem node {j h : X → Option X} {n : ℕ} {t u v : Named X X}
    (e : Named.mapAt j h n (.node x u v) = some t) :
    ∃ z r s, j x = some z ∧ t = .node z r s := by
  cases n with
  | zero => contradiction
  | succ n =>
    change (j x).bind (fun z => (Named.mapAt j h n u).bind fun r =>
      (Named.mapAt j h n v).bind fun s => some (.node z r s)) = some t at e
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨z,p,r,_,s,_,q⟩ := e
    exact ⟨z,r,s,p,(Option.some.inj q).symm⟩

variable (a : Rules A F N S)
include a

theorem change_iff {g : ℕ → ℕ} (m : StrictMono g) (r : F.Fin x) (t : F.Fin y)
    (p : F.rename (change F g) x = some d) (q : F.rename (change F g) y = some k) :
    x < y ↔ d < k := by
  refine ⟨fun l => a.model.law.strict _ _ r.1 t.1 l _ (change_on a.model m
    (List.forall_mem_append.mpr ⟨r.2,t.2⟩)) _ _ p q,?_⟩
  intro l
  rcases lt_trichotomy x y with z|rfl|z
  · exact z
  · exact (l.ne (Option.some.inj (p.symm.trans q))).elim
  exact (l.asymm (a.model.law.strict _ _ t.1 r.1 z _ (change_on a.model m
    (List.forall_mem_append.mpr ⟨t.2,r.2⟩)) _ _ q p)).elim

theorem joint_head (v : A.Cover N S F.real b w) (t : Tagged F.c b.old)
    (o : b.old ⊆ c.old) (p : b.high = [] ∨ b.high = c.high)
    (u : Tagged F.c c.old) (l : c.old.Pairwise (· < ·)) (h : c.high.Pairwise (· < ·))
    (r : Fresh F c.old f) (m : d ∈ w) (i : x ∈ (A.site.tree d).heads) :
    ∃ z y, F.rename (reprice F b c) x = some z ∧ F.Fin z ∧
      F.rename (restore F c f) z = some y ∧ F.rename (restore F b f) x = some y := by
  have g := v.supply _ m
  have real := a.src.real _ g _ i
  have sub : F.q.support x ⊆ A.site.q.support d := by rw [← a.query];exact a.sup.head g i
  have all : b.high ⊆ c.high := by rcases p with e|e <;> rw [e] <;> simp
  have onx := (labels a.toSide v m l h o all).sub sub
  obtain ⟨z,e,j,q⟩ := a.model.law.run _ real _ onx
  have tags : Tagged F.c (F.q.support z) := by
    intro b' m'
    obtain ⟨_,_,e'⟩ := Table.memberRight (Table.map_iff.mp q) m'
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e'
    exact ⟨_,rfl⟩
  have onz := change_on a.model (spread_mono a.model l u r) tags
  obtain ⟨y,w',_⟩ := a.model.law.run _ j _ onz
  refine ⟨z,y,e,⟨j,tags⟩,w',a.model.law.compose _ real _ onx _ e _ onz _ w' _ ?_⟩
  intro z' k'
  obtain ⟨n,lt,eq⟩ := (v.full _).mp (List.mem_flatMap.mpr ⟨_,m,sub k'⟩)
  rw [eq,a.codec];exact agree a.model u v.high o p t lt

variable (tree : RenameTree A F N S) (bottom : ∀ z, ¬ z < A.site.empty)
include tree bottom

theorem letter (v : A.Cover N S F.real b w) (t : Tagged F.c b.old)
    (o : b.old ⊆ c.old) (p : b.high = c.high) (u : Tagged F.c c.old)
    (l : c.old.Pairwise (· < ·)) (h : c.high.Pairwise (· < ·)) (r : Fresh F c.old f)
    (m : d ∈ w) (j : F.Fin y) (e : F.rename (restore F c f) y = some k) :
    ∃ z, F.rename (reprice F b c) d = some z ∧ (z < y ↔ Root A F b [d] f k) := by
  have g := v.supply _ m
  obtain ⟨x,_,eq⟩ := a.src.one _ g
  have i : x ∈ (A.site.tree d).heads := by rw [eq];exact .head _
  obtain ⟨z,y',pz,vz,wz,ex⟩ := joint_head a v t o (.inr p) u l h r m i
  obtain ⟨d',pd,vd,md⟩ := tree.run _ g _ (labels a.toSide v m l h o (by rw [p];exact List.Subset.refl _))
  rw [eq] at md
  obtain ⟨z',_,_,q,eq'⟩ := node md
  obtain rfl := Option.some.inj (q.symm.trans pz)
  obtain ⟨t',one⟩ := a.single _ j.1
  have lt := change_iff a (spread_mono a.model l u r) vz j wz e
  refine ⟨_,pd,?_⟩
  rw [Root,R5ZTipDepth.top,eq,List.forall_mem_singleton]
  constructor
  · intro b'
    have below := ((R5ZSiteTwo.tree_cut (P:=fun h => h < y) a.src vd t' one bottom
      (fun _ => Iff.rfl)).mpr b').2
    rw [eq'] at below
    exact ⟨_,ex,lt.mp (below _ List.mem_cons_self)⟩
  rintro ⟨_,run,less⟩
  obtain rfl := Option.some.inj (run.symm.trans ex)
  rw [a.src.order _ _ vd t',eq',one]
  exact .head (lt.mpr less)

omit a tree bottom in
theorem word_iff {u : List X} (m : w.mapM (F.rename (reprice F b (unionBook b c))) = some u)
    (n : F.rename (reprice F c (unionBook b c)) d = some y) :
    JointLT F b w c [d] ↔ u < [y] := by
  have right : [d].mapM (F.rename (reprice F c (unionBook b c))) = some [y] :=
    Table.map_iff.mpr (.cons n .nil)
  refine ⟨?_,fun i => ⟨_,_,m,right,i⟩⟩
  rintro ⟨_,_,g,h,i⟩
  obtain rfl := Option.some.inj (g.symm.trans m)
  obtain rfl := Option.some.inj (h.symm.trans right)
  exact i

/-- 共同册只增旧项。右边稳定实头压紧后，重标并复原恰得原界。 -/
theorem joint (v : A.Cover N S F.real b w) (t : Tagged F.c b.old)
    (j : F.Fin k) (s : A.stable k = true) (r : Fresh F (b.old ++ F.q.support k) f)
    (e : F.dense k = some d) (q : A.raise k = some (plain F k,[d])) :
    JointLT F b w (plain F k) [d] ↔ Root A F b w f k := by
  let c := unionBook b (plain F k)
  have p : b.high = c.high := by
    apply v.high.eq_of_mem_iff (ordered _)
    simp
  have o : b.old ⊆ c.old := (included _ _).1
  have u : Tagged F.c c.old := by
    intro z h
    simp only [c,unionBook,List.mem_dedup,List.mem_insertionSort,List.mem_append] at h
    exact h.elim (t _) (j.2 _)
  have freshC : Fresh F c.old f := r.sub (by intro z h;simpa [c,unionBook,plain] using h)
  have vd := a.cover _ j.1 _ _ q
  have real : F.real d := by
    obtain ⟨_,d',eq,g,_⟩ := (a.self _ j.1 _ _ q).mp s
    exact (List.singleton_inj.mp eq).symm ▸ g
  have root : d ∈ (A.site.tree d).heads := by rw [(a.single _ real).2];exact .head _
  obtain ⟨y,k',i,g,w',dk⟩ := joint_head a vd j.2 (included _ _).2 (.inl rfl) u
    (ordered _) (ordered _) freshC List.mem_cons_self root
  have eq := Option.some.inj (dk.symm.trans (dense_restore a.model j e
    (r.sub (by intro z h;exact List.mem_append_right _ h))))
  subst k'
  cases w with
  | nil =>
    rw [word_iff (u:=[]) (Table.map_iff.mpr .nil) i]
    simp [Root,R5ZTipDepth.top]
  | cons x w =>
    obtain ⟨z,run,lt⟩ := letter a tree bottom v t o p u (ordered _) (ordered _)
      freshC List.mem_cons_self g w'
    obtain ⟨w₁,m⟩ := (Table.map_all (xs:=w) (f:=F.rename (reprice F b c))).mpr (by
      intro h l
      have mem : h ∈ x :: w := .tail _ l
      obtain ⟨_,d',_⟩ := tree.run _ (v.supply _ mem) _
        (labels a.toSide v mem (ordered _) (ordered _) o (by rw [p];exact List.Subset.refl _))
      exact ⟨_,d'⟩)
    have all : (x::w).mapM (F.rename (reprice F b c)) = some (z::w₁) :=
      Table.map_iff.mpr (.cons run (Table.map_iff.mp m))
    rw [word_iff all i,List.cons_lt_cons_iff]
    exact (or_iff_left (fun h => List.not_lt_nil _ h.2)).trans lt

theorem bound (v : F.Fin x) (j : F.Fin k) (s : A.stable k = true)
    (e : A.raise x = some (b,w)) (r : Fresh F (b.old ++ F.q.support k) f) :
    x < k ↔ Root A F b w f k := by
  obtain ⟨d,u,q⟩ := a.point _ j s
  rw [a.compare _ _ v.1 j.1 _ _ _ _ e q]
  exact joint a tree bottom (a.cover _ v.1 _ _ e)
    (fun z h => v.2 _ ((a.uses _ v.1 _ _ e z).mpr (.inl h))) j s r u q
end R5ZFrontBound
