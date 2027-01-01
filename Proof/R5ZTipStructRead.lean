import R5ZTipStructInverse

namespace R5ZTipStruct
variable {X Y A B : Type}

def Ext (f g : A → Option B) := ∀ x y, f x = some y → g x = some y

theorem Ext.batch {f g : A → Out X Y B} (e : Ext f g) :
    Ext (R5ZTipStruct.batch f) (R5ZTipStruct.batch g) := by
  intro l r h
  obtain ⟨xs,b,rfl⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨_,R5Z.Joint.Program.extends_gather e _ _ b,rfl⟩

structure Grows (s t : Stage X Y) : Prop where
  tip : Ext s.convertTip t.convertTip
  tree : Ext s.cross t.cross
  packet : Ext s.change t.change

theorem Grows.price {s t : Stage X Y} (e : Grows s t) : Ext s.price t.price := by
  intro p y h
  obtain ⟨r,b,rfl⟩ := Option.map_eq_some_iff.mp h
  exact Option.map_eq_some_iff.mpr ⟨_,e.packet _ _ b,rfl⟩

variable {a : Codec X} {b : Codec Y} {f : Pass X Y} {g : Pass Y X}
  {p : Scope X} {q : Scope Y} {m n : ℕ}

theorem read_odd {s : Stage X Y} {j : ℕ} {c : List (ℕ × Packet X)} {h : List (Tree X)}
    {out : List (X × Y) × Tip Y} (r : tipStep a b f m s (.odd j c h) = some out) :
    ∃ u d v k, batch s.price c = some (u,d) ∧ batch s.cross h = some (v,k) ∧
      out = (u ++ v,.odd j d k) := by
  obtain ⟨⟨u,d⟩,e,t⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,w,rfl⟩ := Option.map_eq_some_iff.mp t
  obtain ⟨⟨v,k⟩,z,rfl⟩ := Option.map_eq_some_iff.mp w
  exact ⟨u,d,v,k,e,z,rfl⟩

theorem read_even {s : Stage X Y} {k : Grade} {x : X} {w : List (Packet X)}
    {out : List (X × Y) × Tip Y} (r : tipStep a b f m s (.even k x w) = some out) :
    ∃ h atoms u names z y v, a.compressTip m k x w = some (h,atoms) ∧
      batch s.convertTip atoms = some (u,names) ∧ f.head h = some z ∧
      b.expandTip m k z names = some (y,v) ∧ out = (u ++ [(h,z)],.even k y v) := by
  obtain ⟨⟨h,atoms⟩,e,t⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨⟨u,names⟩,d,j⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨_,c,rfl⟩ := Option.map_eq_some_iff.mp j
  obtain ⟨z,l,b'⟩ := Option.bind_eq_some_iff.mp c
  obtain ⟨⟨y,v⟩,s',rfl⟩ := Option.map_eq_some_iff.mp b'
  exact ⟨h,atoms,u,names,z,y,v,e,d,l,s',rfl⟩

theorem read_cross {s : Stage X Y} {t : Tip X} {l : Packet X} {out : List (X × Y) × Tree Y}
    (r : crossStep s (.mk t l) = some out) :
    ∃ u d v k, s.convertTip t = some (u,d) ∧ s.change l = some (v,k) ∧ out = (u ++ v,.mk d k) := by
  obtain ⟨⟨u,d⟩,e,j⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,w,rfl⟩ := Option.map_eq_some_iff.mp j
  obtain ⟨⟨v,k⟩,z,rfl⟩ := Option.map_eq_some_iff.mp w
  exact ⟨u,d,v,k,e,z,rfl⟩

theorem read_change {s : Stage X Y} {kids : List (Tree X)} {x : X}
    {out : List (X × Y) × Packet Y} (r : changeStep f s (.mk kids x) = some out) :
    ∃ u d y, batch s.cross kids = some (u,d) ∧ f.small x = some y ∧ out = (u,.mk d y) := by
  obtain ⟨⟨u,d⟩,e,j⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨_,w,rfl⟩ := Option.map_eq_some_iff.mp j
  obtain ⟨y,z,rfl⟩ := Option.map_eq_some_iff.mp w
  exact ⟨u,d,y,e,z,by simp⟩

theorem grows_one (n : ℕ) : Grows (stage a b f m n) (stage a b f m (n+1)) := by
  induction n with
  | zero => constructor <;> intro x y h <;> contradiction
  | succ n ih =>
    constructor
    · rintro (_|⟨j,c,h⟩|⟨k,x,w⟩) out r
      · exact r
      · obtain ⟨u,d,v,l,e,z,rfl⟩ := read_odd (a := a) (b := b) (f := f) (m := m)
          (s := stage a b f m n) r
        change tipStep a b f m (stage a b f m (n+1)) (.odd j c h) = _
        simp [tipStep,seq,ih.price.batch _ _ e,ih.tree.batch _ _ z]
      · obtain ⟨h,atoms,u,names,z,y,v,e,d,t,l,rfl⟩ := read_even (a := a) (b := b) (f := f)
          (m := m) (s := stage a b f m n) r
        change tipStep a b f m (stage a b f m (n+1)) (.even k x w) = _
        simp [tipStep,seq,e,ih.tip.batch _ _ d,t,l]
    · rintro ⟨t,l⟩ out r
      obtain ⟨u,d,v,k,e,z,rfl⟩ := read_cross (s := stage a b f m n) r
      change crossStep (stage a b f m (n+1)) (.mk t l) = _
      simp [crossStep,seq,ih.tip _ _ e,ih.packet _ _ z]
    · rintro ⟨kids,x⟩ out r
      obtain ⟨u,d,y,e,z,rfl⟩ := read_change (f := f) (s := stage a b f m n) r
      change changeStep f (stage a b f m (n+1)) (.mk kids x) = _
      simp [changeStep,seq,ih.tree.batch _ _ e,z]

theorem grows {r : ℕ} (h : n ≤ r) : Grows (stage a b f m n) (stage a b f m r) := by
  induction r, h using Nat.le_induction with
  | base => constructor <;> exact fun _ _ h => h
  | succ r _ ih =>
    have e := grows_one (a := a) (b := b) (f := f) (m := m) r
    exact ⟨fun _ _ w => e.tip _ _ (ih.tip _ _ w),fun _ _ w => e.tree _ _ (ih.tree _ _ w),
      fun _ _ w => e.packet _ _ (ih.packet _ _ w)⟩

/-- 输出来自任意一次成功预算，反向预算只须大于原始森林大小且不低于正向预算。 -/
theorem read_forest [SizeOf X] (law : Law a b f g p q m) {l : List (Tree X)}
    (ok : ∀ t ∈ l, p.tree t) {log : List (X × Y)} {out : List (Tree Y)}
    (run : forest a b f m n l = some (log,out)) {r : ℕ} (nr : n ≤ r) (lt : sizeOf l < r) :
    forest b a g m r out = some (log.map Prod.swap,l) ∧ Calls p q f g log ∧
    (∀ i, i ∈ l.flatMap (Tree.support a.leaves) ↔ i ∈ out.flatMap (Tree.support b.leaves)) := by
  obtain ⟨u,y,e,d,c,t⟩ := round_forest law ok lt
  have z := (grows (a := a) (b := b) (f := f) (m := m) nr).tree.batch _ _ run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (z.symm.trans e))
  exact ⟨d,c,t⟩

theorem injective_forest [SizeOf X] (law : Law a b f g p q m)
    {l k : List (Tree X)} (ok : ∀ t ∈ l, p.tree t) (ok' : ∀ t ∈ k, p.tree t)
    {u v : List (X × Y)} {out : List (Tree Y)} {n' : ℕ}
    (left : forest a b f m n l = some (u,out)) (right : forest a b f m n' k = some (v,out)) :
    l = k := by
  let r := max (n + sizeOf l) (n' + sizeOf k) + 1
  have s := (read_forest law ok left (r := r) (by unfold r; omega) (by unfold r; omega)).1
  have t := (read_forest law ok' right (r := r) (by unfold r; omega) (by unfold r; omega)).1
  exact (Prod.mk.inj (Option.some.inj (s.symm.trans t))).2

end R5ZTipStruct
