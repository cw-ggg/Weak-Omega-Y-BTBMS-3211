import R5ZTipStructRun

namespace R5ZTipStruct
variable {X Y A B : Type}

/-- 局部压名、按原字典解名。`low` 只指压头内可见的普通尾，
    高名的头内叶在另一份字典中。 -/
structure Packed (a : Codec X) (m : ℕ) (k : Grade) (x : X) (w : List (Packet X))
    (h : X) (atoms : List (Tip X)) : Prop where
  read : a.compressTip m k x w = some (h,atoms)
  write : a.expandTip m k h atoms = some (x,w)
  cover : ∀ t, t ∈ atoms ↔ t ∈ collect w
  unique : atoms.Nodup
  low : ∀ i, i ∈ tails a.leaves w ↔ i < m ∧ i ∈ a.headLeaves h
  high : ∀ i, m ≤ i → (i ∈ a.headLeaves h ↔ i < m + atoms.length)

structure Scope (X : Type) where
  tip : Tip X → Prop
  tree : Tree X → Prop
  packet : Packet X → Prop
  entry : X → Prop
  less : Tip X → Tip X → Prop

/-- 两侧的局部条件。`entry` 可取同侧原号实头的严格下段。 -/
structure Law (a : Codec X) (b : Codec Y) (f : Pass X Y) (g : Pass Y X)
    (p : Scope X) (q : Scope Y) (m : ℕ) : Prop where
  tree : ∀ {t l}, p.tree (.mk t l) → p.tip t ∧ p.packet l
  kids : ∀ {kids v}, p.packet (.mk kids v) → ∀ t ∈ kids, p.tree t
  charges : ∀ {j c h}, p.tip (.odd j c h) → ∀ r ∈ c, p.packet r.2
  high : ∀ {j c h}, p.tip (.odd j c h) → ∀ t ∈ h, p.tree t
  atom : ∀ {k x w}, p.tip (.even k x w) → ∀ t ∈ collect w, p.tip t
  small : ∀ {kids v}, p.packet (.mk kids v) → ∃ y, f.small v = some y ∧ g.small y = some v ∧
    ∀ i, i ∈ a.leaves v ↔ i ∈ b.leaves y
  pack : ∀ {k x w}, p.tip (.even k x w) → ∃ h atoms, Packed a m k x w h atoms ∧
    atoms.Pairwise p.less ∧ p.entry h
  head : ∀ h, p.entry h → ∃ z, f.head h = some z ∧ g.head z = some h ∧ q.entry z ∧
    ∀ i, i ∈ a.headLeaves h ↔ i ∈ b.headLeaves z
  order : ∀ {k x w}, p.tip (.even k x w) → ∀ t ∈ collect w, ∀ u ∈ collect w,
    p.less t u → ∀ n r s t' u', (stage a b f m n).convertTip t = some (r,t') →
      (stage a b f m n).convertTip u = some (s,u') → q.less t' u'
  unpack : ∀ k z (names : List (Tip Y)), q.entry z → names.Pairwise q.less → names.Nodup →
    (∀ i, m ≤ i → (i ∈ b.headLeaves z ↔ i < m + names.length)) →
    ∃ y v, Packed b m k y v z names

variable {a : Codec X} {b : Codec Y} {f : Pass X Y} {g : Pass Y X}
  {p : Scope X} {q : Scope Y} {m : ℕ}

/-- 每次实际调头都有入口依据，以及同一对输入输出。 -/
def Calls (p : Scope X) (q : Scope Y) (f : Pass X Y) (g : Pass Y X)
    (log : List (X × Y)) : Prop :=
  ∀ r ∈ log, p.entry r.1 ∧ q.entry r.2 ∧ f.head r.1 = some r.2 ∧ g.head r.2 = some r.1

theorem Calls.append {u v : List (X × Y)} (s : Calls p q f g u) (t : Calls p q f g v) :
    Calls p q f g (u ++ v) := by
  intro r e
  exact (List.mem_append.mp e).elim (s r) (t r)

def Round (p : Scope X) (q : Scope Y) (f : Pass X Y) (g : Pass Y X)
    (go : A → Out X Y B) (back : B → Out Y X A)
    (sa : A → List ℕ) (sb : B → List ℕ) (x : A) : Prop :=
  ∃ log y, go x = some (log,y) ∧ back y = some (log.map Prod.swap,x) ∧
    Calls p q f g log ∧ ∀ i, i ∈ sa x ↔ i ∈ sb y

variable {go : A → Out X Y B} {back : B → Out Y X A} {sa : A → List ℕ} {sb : B → List ℕ}

theorem round_batch {l : List A} (h : ∀ x ∈ l, Round p q f g go back sa sb x) :
    ∃ log ys, batch go l = some (log,ys) ∧ batch back ys = some (log.map Prod.swap,l) ∧
      Calls p q f g log ∧ (∀ i, i ∈ l.flatMap sa ↔ i ∈ ys.flatMap sb) ∧ ys.length = l.length := by
  induction l with
  | nil => exact ⟨[],[],rfl,rfl,by simp [Calls],fun _ => Iff.rfl,rfl⟩
  | cons x l ih =>
    obtain ⟨u,y,a₁,a₂,c,e⟩ := h x List.mem_cons_self
    obtain ⟨v,ys,b₁,b₂,d,w,len⟩ := ih (fun t r => h t (List.mem_cons_of_mem _ r))
    refine ⟨u ++ v,y::ys,batch_cons a₁ b₁,?_,c.append d,?_,by simp [len]⟩
    · rw [List.map_append]; exact batch_cons a₂ b₂
    · intro i; simp only [List.flatMap_cons,List.mem_append,e i,w i]

theorem Packed.split {k : Grade} {x h : X} {w : List (Packet X)} {atoms : List (Tip X)}
    (r : Packed a m k x w h atoms) (i : ℕ) :
    i ∈ (Tip.even k x w).support a.leaves ↔
      (i < m ∧ i ∈ a.headLeaves h) ∨ i ∈ atoms.flatMap (Tip.support a.leaves) := by
  rw [Tip.support,← List.flatMap_def,← r.low]
  conv_rhs => rw [List.mem_flatMap]
  simp only [r.cover]
  exact zones_split _ _ _

theorem round_price {s : Stage X Y} {t : Stage Y X} {r : ℕ × Packet X}
    (h : Round p q f g s.change t.change (Packet.support a.leaves) (Packet.support b.leaves) r.2) :
    Round p q f g s.price t.price (chargeSupport a.leaves) (chargeSupport b.leaves) r := by
  obtain ⟨i,x⟩ := r
  obtain ⟨log,y,e,d,c,z⟩ := h
  refine ⟨log,(i,y),?_,?_,c,?_⟩
  · simp only [Stage.price,e,Option.map_some]
  · simp only [Stage.price,d,Option.map_some]
  · simpa only [chargeSupport] using z

theorem batch_member {l : List A} {ys : List B} {log : List (X × Y)}
    (e : batch go l = some (log,ys)) (y : B) (m : y ∈ ys) :
    ∃ x ∈ l, ∃ u, go x = some (u,y) := by
  induction l generalizing log ys with
  | nil => rw [batch_nil] at e; cases e; contradiction
  | cons x xs ih =>
    obtain ⟨u,v,z,zs,a,d,rfl,rfl⟩ := unbatch e
    rcases List.mem_cons.mp m with rfl | h
    · exact ⟨x,List.mem_cons_self,u,a⟩
    obtain ⟨t,w,r,s⟩ := ih d h
    exact ⟨t,List.mem_cons_of_mem _ w,r,s⟩

theorem batch_order {l : List A} {ys : List B} {log : List (X × Y)}
    {lt : A → A → Prop} {rel : B → B → Prop}
    (e : batch go l = some (log,ys)) (o : l.Pairwise lt)
    (s : ∀ t ∈ l, ∀ u ∈ l, lt t u → ∀ r v t' u', go t = some (r,t') →
      go u = some (v,u') → rel t' u') : ys.Pairwise rel := by
  induction l generalizing log ys with
  | nil => rw [batch_nil] at e; cases e; exact .nil
  | cons x xs ih =>
    obtain ⟨u,v,z,zs,a,d,rfl,rfl⟩ := unbatch e
    obtain ⟨b,c⟩ := List.pairwise_cons.mp o
    refine List.pairwise_cons.mpr ⟨?_,ih d c fun t h w k =>
      s t (List.mem_cons_of_mem _ h) w (List.mem_cons_of_mem _ k)⟩
    intro y m
    obtain ⟨t,w,r,k⟩ := batch_member d y m
    exact s x List.mem_cons_self t (List.mem_cons_of_mem _ w) (b t w) u r z y a k

theorem batch_image {l : List A} {ys : List B} {log : List (X × Y)}
    (e : batch go l = some (log,ys)) {x : A} (m : x ∈ l) {u : List (X × Y)} {y : B}
    (r : go x = some (u,y)) : y ∈ ys := by
  induction l generalizing log ys with
  | nil => contradiction
  | cons t xs ih =>
    obtain ⟨v,w,z,zs,a,d,rfl,rfl⟩ := unbatch e
    rcases List.mem_cons.mp m with rfl | h
    · cases a.symm.trans r; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih d h)

theorem batch_nodup {l : List A} {ys : List B} {log : List (X × Y)}
    (e : batch go l = some (log,ys)) (o : ys.Nodup) : l.Nodup := by
  induction l generalizing log ys with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨u,v,z,zs,a,d,rfl,rfl⟩ := unbatch e
    obtain ⟨b,c⟩ := List.nodup_cons.mp o
    exact List.nodup_cons.mpr ⟨fun m => b (batch_image d m a),ih d c⟩

end R5ZTipStruct
